module

public import Nullity.Dominance
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

private theorem scale_zero (q : ℤ) (r : ℂ) (hr : r^2 = -(q:ℂ)) (hn : r ≠ 0) (t : Tree) :
    let ev := eval₂RingHom (Int.castRingHom ℂ) (((q:ℂ)-1)/r)
    r^t.size * ev t.spec.1 = ((law q t).1.coeff 0 : ℂ) ∧
    r^t.size * ev t.spec.2 = r * ((law q t).2.coeff 0 : ℂ) := by
  induction t with
  | tip =>
    have e (x : ℂ) : eval₂RingHom (Int.castRingHom ℂ) x X = x := eval₂_X _ _
    simp [size, spec, law, e]
    field_simp
  | link a b ha hb =>
    let ev := eval₂RingHom (Int.castRingHom ℂ) (((q:ℂ)-1)/r)
    obtain ⟨ha₁,ha₂⟩ := ha
    obtain ⟨hb₁,hb₂⟩ := hb
    simp only [size, spec, law, pow_add, map_sub, map_mul, coeff_add, mul_coeff_zero,
      coeff_sub, coeff_C_zero, coeff_X_zero, coeff_one, ite_true, sub_zero, add_zero,
      zero_mul, one_mul, Int.cast_add, Int.cast_mul]
    constructor
    · calc
        _ = (r^a.size * ev a.spec.1) * (r^b.size * ev b.spec.1) -
            (r^a.size * ev a.spec.2) * (r^b.size * ev b.spec.2) := by unfold ev; ring
        _ = _ := by
          unfold ev
          rw [ha₁, hb₁, ha₂, hb₂, show (q:ℂ) = -(r^2) by rw [hr, neg_neg]]
          ring
    · calc
        _ = (r^a.size * ev a.spec.2) * (r^b.size * ev b.spec.1) := by unfold ev; ring
        _ = _ := by unfold ev; rw [ha₂, hb₁]; ring

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem spectral_zero {a b : Tree} (h : a.adjacency.charpoly = b.adjacency.charpoly) :
    (distribution K a).coeff 0 = (distribution K b).coeff 0 := by
  have hs := congrArg Polynomial.natDegree h
  rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, card_V, card_V] at hs
  rw [adjacency_charpoly, adjacency_charpoly] at h
  let q : ℤ := Fintype.card K
  let r := Complex.I * (Real.sqrt (q : ℝ) : ℂ)
  have hp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by have : 2 ≤ q := field_size K; omega)
  have hr : r^2 = -(q:ℂ) := by
    unfold r; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt hp.le, Complex.ofReal_intCast, neg_one_mul]
  have hn : r ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')
  rw [distribution_eq, distribution_eq]
  apply Int.cast_injective (α := ℂ)
  rw [← (scale_zero q r hr hn a).1, ← (scale_zero q r hr hn b).1, hs, h]

theorem spectral_zero_probability {a b : Tree}
    (h : a.adjacency.charpoly = b.adjacency.charpoly) :
    ((distribution K a).coeff 0 : ℚ) / Fintype.card (a.V → K) =
    ((distribution K b).coeff 0 : ℚ) / Fintype.card (b.V → K) := by
  have hs := congrArg Polynomial.natDegree h
  rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at hs
  rw [spectral_zero K h, Fintype.card_fun, Fintype.card_fun, hs]

end Nullity.Tree
