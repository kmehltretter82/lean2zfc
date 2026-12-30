/-!
# Shared helpers

De Bruijn renaming utilities used by both `PureZFC` and `ZLeanCore`.
-/

namespace Lean2ZFC

/-- Lift an index renaming under one binder: index `0` (the freshly bound variable)
stays fixed, index `n+1` is renamed via `f n` and shifted by one. -/
def liftRen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1

/-- Boolean guard for `Option` computations. -/
def req (b : Bool) : Option Unit := if b then some () else none

end Lean2ZFC
