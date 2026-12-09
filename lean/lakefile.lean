import Lake
open Lake DSL

package c100 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib C100 where
  roots := #[`C100]
