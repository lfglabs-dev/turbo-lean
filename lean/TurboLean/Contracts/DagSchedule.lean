import TurboLean.PolicyGates

namespace TurboLean.Contracts

structure DagNode where
  id : Nat
  deps : List Nat
  weight : Nat

abbrev DagGraph := List DagNode
abbrev SchedulePlan := List Nat

def strictlyBefore (depPos nodePos : Nat) : Bool :=
  if depPos < UInt64.size ∧ nodePos < UInt64.size then
    PolicyGates.verifyDagScheduleStep 0 0 0 depPos.toUInt64 nodePos.toUInt64
  else decide (depPos < nodePos)

theorem strictlyBefore_iff (depPos nodePos : Nat) :
    strictlyBefore depPos nodePos = true ↔ depPos < nodePos := by
  unfold strictlyBefore
  split <;> simp_all [PolicyGates.verifyDagScheduleStep, UInt64.lt_iff_toNat_lt, UInt64.size] <;> omega

def validateSchedulePlan (g : DagGraph) (plan : SchedulePlan) : Bool :=
  let ids := g.map DagNode.id
  decide plan.Nodup && ids.all plan.contains && plan.all ids.contains &&
    g.all fun node => node.deps.all fun dep =>
      decide (dep ∈ ids → strictlyBefore (plan.idxOf dep) (plan.idxOf node.id) = true)

theorem validateSchedulePlan_sound (g : DagGraph) (plan : SchedulePlan)
    (accepted : validateSchedulePlan g plan = true) :
    plan.Nodup ∧ (∀ id, id ∈ g.map DagNode.id → id ∈ plan) ∧
    (∀ id, id ∈ plan → id ∈ g.map DagNode.id) ∧
    ∀ node ∈ g, ∀ dep ∈ node.deps, dep ∈ g.map DagNode.id →
      plan.idxOf dep < plan.idxOf node.id := by
  simpa [validateSchedulePlan, List.all_eq_true, strictlyBefore_iff, and_assoc] using accepted

theorem validateSchedulePlan_no_self_loop (g : DagGraph) (plan : SchedulePlan)
    (accepted : validateSchedulePlan g plan = true)
    (node : DagNode) (hnode : node ∈ g) :
    node.id ∉ node.deps := by
  intro hself
  have hlt := (validateSchedulePlan_sound g plan accepted).2.2.2 node hnode node.id hself
    (List.mem_map.mpr ⟨node, hnode, rfl⟩)
  exact Nat.lt_irrefl _ hlt

theorem validateSchedulePlan_no_two_cycle (g : DagGraph) (plan : SchedulePlan)
    (accepted : validateSchedulePlan g plan = true)
    (a b : DagNode) (ha : a ∈ g) (hb : b ∈ g)
    (hab : b.id ∈ a.deps) (hba : a.id ∈ b.deps) :
    False := by
  have h := (validateSchedulePlan_sound g plan accepted).2.2.2
  have h1 := h a ha b.id hab (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have h2 := h b hb a.id hba (List.mem_map.mpr ⟨a, ha, rfl⟩)
  omega

def admitSchedulePlan (g : DagGraph) (candidate fallback : SchedulePlan) : Option SchedulePlan :=
  if validateSchedulePlan g candidate then
    some candidate
  else if validateSchedulePlan g fallback then
    some fallback
  else
    none

theorem admitSchedulePlan_sound (g : DagGraph) (candidate fallback out : SchedulePlan)
    (h : admitSchedulePlan g candidate fallback = some out) :
    out.Nodup ∧ (∀ id, id ∈ g.map DagNode.id → id ∈ out) ∧
    (∀ id, id ∈ out → id ∈ g.map DagNode.id) ∧
    ∀ node ∈ g, ∀ dep ∈ node.deps, dep ∈ g.map DagNode.id →
      out.idxOf dep < out.idxOf node.id := by
  unfold admitSchedulePlan at h
  by_cases hc : validateSchedulePlan g candidate = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact validateSchedulePlan_sound g candidate hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hf : validateSchedulePlan g fallback = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact validateSchedulePlan_sound g fallback hf
    · simp [hf] at h

theorem admitSchedulePlan_self_loop_none (g : DagGraph) (candidate fallback : SchedulePlan)
    (node : DagNode) (hnode : node ∈ g) (hself : node.id ∈ node.deps) :
    admitSchedulePlan g candidate fallback = none := by
  cases hadm : admitSchedulePlan g candidate fallback with
  | none => rfl
  | some out =>
    exfalso
    have hsnd := admitSchedulePlan_sound g candidate fallback out hadm
    have hlt := hsnd.2.2.2 node hnode node.id hself (List.mem_map.mpr ⟨node, hnode, rfl⟩)
    exact Nat.lt_irrefl _ hlt

private def exampleGraph : DagGraph := [⟨1, [0], 1⟩, ⟨2, [1], 2⟩]
#guard validateSchedulePlan exampleGraph [1, 2]
#guard !validateSchedulePlan exampleGraph [2, 1]
#guard !validateSchedulePlan exampleGraph [1]
#guard !validateSchedulePlan exampleGraph [1, 2, 2]
#guard admitSchedulePlan exampleGraph [2, 1] [1, 2] == some [1, 2]
#guard admitSchedulePlan [⟨1, [1], 1⟩] [1] [1] == none
#print axioms validateSchedulePlan_sound
#print axioms validateSchedulePlan_no_self_loop
#print axioms validateSchedulePlan_no_two_cycle
#print axioms admitSchedulePlan_sound
#print axioms admitSchedulePlan_self_loop_none

end TurboLean.Contracts
