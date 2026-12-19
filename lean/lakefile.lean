import Lake
open Lake DSL

package «MockLiePBW» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «MockLiePBW» where
  roots := #[`MockLiePBW]
