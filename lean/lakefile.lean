import Lake
open Lake DSL

package squarefreeVeronese where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib SquarefreeVeronese where
  roots := #[`SquarefreeVeronese]
