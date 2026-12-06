/-!
# External assumptions (none)

This repository proves all public theorems in `main.lean` without `sorry` and without
any custom or literature axioms. Every public theorem rests solely on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib and
the Stacks Project in Lean (`AxiomMath/Stacks`).

This file is retained as an explicit empty trust-boundary sentinel mirroring
`AxiomMath/erh-totally-real/external.lean`: no file in the repository declares an `axiom`.
-/

namespace External

end External
