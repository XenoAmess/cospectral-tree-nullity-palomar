module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Basic
public import Nullity.Definitions

@[expose] public section

namespace Nullity.Weights

variable (s t : ℤ)

@[simp] theorem F_zero : F s t 0 = 1 := by rw [F]

@[simp] theorem F_one : F s t 1 = s := by rw [F]

theorem F_step (n : ℕ) : F s t (n + 2) = s * F s t (n + 1) + t * F s t n :=
  by rw [F]

end Nullity.Weights
