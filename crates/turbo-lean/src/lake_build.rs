//! Lake environment resolution, `/dev/shm` file-split & project-summary stat caching,
//! `.olean` freshness tracking, CAS artifact staging, and `turbo-lean build` execution.

mod build;
mod cache;
mod env;
mod freshness;
mod impact;
pub mod native_link;
mod policy;

pub use self::build::*;
pub use self::cache::*;
pub(crate) use self::env::*;
pub use self::freshness::*;
pub use self::impact::*;
pub use self::native_link::{lean_native_bin, native_link_enabled, LEAN_NATIVE_BIN_ENV, NATIVE_LINK_ENV};
pub(crate) use self::policy::*;

#[cfg(test)]
mod tests;
