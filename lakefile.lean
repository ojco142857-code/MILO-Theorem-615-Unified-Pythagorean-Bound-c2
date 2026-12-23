import Lake
open Lake DSL

package «Teorema615CotaF4GQW» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema615CotaF4GQW» where
  roots := #[`Teorema615CotaF4GQW, `Teorema615CotaF4GQWVerificado]
