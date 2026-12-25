module

public import Nullity.Tree
public import Nullity.Continuant
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial Nullity.Weights

theorem spine_spec (G : Bool → Tree) (h : (G true).spec = (G false).spec)
    (bits : ℕ → Bool) (L : ℕ) :
    (spine G bits L).spec = (spine G (fun _ => false) L).spec := by
  have hb (b : Bool) : (G b).spec = (G false).spec := by cases b <;> simp [h]
  induction L generalizing bits with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact hb (bits 0)
    | succ k =>
      rw [spine, spine, spec, spec, hb (bits 0), ih]

theorem spine_size (G : Bool → Tree) (n : ℕ) (h : ∀ b, (G b).size = n)
    (bits : ℕ → Bool) (L : ℕ) (hL : 0 < L) : (spine G bits L).size = n * L := by
  induction L generalizing bits with
  | zero => exact False.elim (Nat.lt_irrefl _ hL)
  | succ k ih =>
    cases k with
    | zero => simp [spine, h]
    | succ j =>
      rw [spine, size, h, ih _ (Nat.succ_pos _)]
      ring

private def pathLaw (G : Bool → Tree) (q : ℤ) (bits : ℕ → Bool) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | n + 1 => law q (spine G bits (n + 1))

private theorem pathLaw_step (G : Bool → Tree) (q : ℤ) (bits : ℕ → Bool) (n : ℕ) :
    pathLaw G q bits (n + 1) =
      let g := law q (G (bits 0))
      let l := pathLaw G q (fun i => bits (i+1)) n
      (g.1 * l.1 + ((1-X)*(C q+X))*g.2*l.2, g.2 * (l.1 - X*l.2)) := by
  cases n with
  | zero => simp [pathLaw, spine]
  | succ j => simp [pathLaw, spine, law]

private def prev (s t : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => F s t n

private theorem next (s t : ℤ) (n : ℕ) :
    F s t (n + 1) = s * F s t n + t * prev s t n := by
  cases n with
  | zero => simp [prev]
  | succ k => exact F_step s t k

private theorem pathLaw_zero (G : Bool → Tree) (q s c t : ℤ)
    (h₀ : ∀ b, ((law q (G b)).1).coeff 0 = s)
    (ha₀ : ∀ b, ((law q (G b)).2).coeff 0 = c) (ht : t = q * c ^ 2)
    (bits : ℕ → Bool) (L : ℕ) :
    (pathLaw G q bits L).1.coeff 0 = F s t L ∧
    (pathLaw G q bits L).2.coeff 0 = c * prev s t L := by
  induction L generalizing bits with
  | zero => simp [pathLaw, prev]
  | succ n ih =>
    rw [pathLaw_step, next]
    obtain ⟨hp, hu⟩ := ih (fun i => bits (i+1))
    simp only [coeff_add, coeff_sub, mul_coeff_zero, coeff_X_zero, coeff_C_zero,
      coeff_one, ite_true, h₀, ha₀, hp, hu, prev]
    subst t
    constructor <;> ring

private def deltaLaw (G : Bool → Tree) (q : ℤ) (bits : ℕ → Bool) (L : ℕ) : ℤ × ℤ :=
  let l := pathLaw G q bits L
  let z := pathLaw G q (fun _ => false) L
  (l.1.coeff 1 - z.1.coeff 1, l.2.coeff 1 - z.2.coeff 1)

private theorem deltaLaw_step (G : Bool → Tree) (q s c t δ : ℤ)
    (h₀ : ∀ b, ((law q (G b)).1).coeff 0 = s)
    (ha₀ : ∀ b, ((law q (G b)).2).coeff 0 = c)
    (h₁ : ((law q (G true)).1).coeff 1 - ((law q (G false)).1).coeff 1 = δ)
    (ha₁ : ((law q (G true)).2).coeff 1 = ((law q (G false)).2).coeff 1)
    (ht : t = q * c ^ 2) (bits : ℕ → Bool) (n : ℕ) :
    deltaLaw G q bits (n + 1) =
      let d := deltaLaw G q (fun i => bits (i+1)) n
      (s * d.1 + q*c*d.2 + δ * ((bits 0).toNat : ℤ) * F s t n, c * d.1) := by
  have hP (b : Bool) : ((law q (G b)).1).coeff 1 =
      ((law q (G false)).1).coeff 1 + δ * (b.toNat : ℤ) := by
    cases b with
    | false => simp
    | true => rw [← h₁, Bool.toNat_true, Nat.cast_one]; ring
  have hU (b : Bool) : ((law q (G b)).2).coeff 1 =
      ((law q (G false)).2).coeff 1 := by cases b <;> simp [ha₁]
  obtain ⟨hp, hu⟩ := pathLaw_zero G q s c t h₀ ha₀ ht (fun i => bits (i+1)) n
  obtain ⟨hp', hu'⟩ := pathLaw_zero G q s c t h₀ ha₀ ht (fun _ => false) n
  unfold deltaLaw
  rw [pathLaw_step, pathLaw_step]
  simp only [coeff_add, coeff_sub, mul_coeff_one, mul_coeff_zero, coeff_X_zero, coeff_X_one,
    coeff_C_zero, coeff_one, ite_true, h₀, ha₀, hp, hu, hp', hu', hP (bits 0), hU (bits 0)]
  apply Prod.ext <;> dsimp <;> ring

private theorem deltaLaw_weighted (G : Bool → Tree) (q s c t δ : ℤ)
    (h₀ : ∀ b, ((law q (G b)).1).coeff 0 = s)
    (ha₀ : ∀ b, ((law q (G b)).2).coeff 0 = c)
    (h₁ : ((law q (G true)).1).coeff 1 - ((law q (G false)).1).coeff 1 = δ)
    (ha₁ : ((law q (G true)).2).coeff 1 = ((law q (G false)).2).coeff 1)
    (ht : t = q * c ^ 2) (bits : ℕ → Bool) (L k : ℕ) :
    F s t k * (deltaLaw G q bits L).1 + q*c*prev s t k * (deltaLaw G q bits L).2 =
      δ * ∑ j ∈ Finset.range L, ((bits j).toNat : ℤ) * (F s t (k+j) * F s t (L-1-j)) := by
  induction L generalizing bits k with
  | zero => simp [deltaLaw, pathLaw]
  | succ n ih =>
    have hs : (∑ j ∈ Finset.range n, ((bits (j+1)).toNat : ℤ) *
        (F s t (k+(j+1)) * F s t (n+1-1-(j+1)))) =
        ∑ j ∈ Finset.range n, ((bits (j+1)).toNat : ℤ) *
        (F s t (k+1+j) * F s t (n-1-j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show k + (j + 1) = k + 1 + j by omega,
          show n + 1 - 1 - (j + 1) = n - 1 - j by omega]
    rw [deltaLaw_step G q s c t δ h₀ ha₀ h₁ ha₁ ht, Finset.sum_range_succ', hs, mul_add δ,
        ← ih (fun i => bits (i+1)) (k+1)]
    simp only [next s t k, prev, Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
    subst t
    ring

theorem spine_coeff (G : Bool → Tree) (q s c t δ : ℤ)
    (h₀ : ∀ b, ((law q (G b)).1).coeff 0 = s)
    (ha₀ : ∀ b, ((law q (G b)).2).coeff 0 = c)
    (h₁ : ((law q (G true)).1).coeff 1 - ((law q (G false)).1).coeff 1 = δ)
    (ha₁ : ((law q (G true)).2).coeff 1 = ((law q (G false)).2).coeff 1)
    (ht : t = q * c ^ 2) (bits : ℕ → Bool) (L : ℕ) (hL : 0 < L) :
    ((law q (spine G bits L)).1).coeff 1 -
      ((law q (spine G (fun _ => false) L)).1).coeff 1 =
      δ * ∑ j ∈ Finset.range L, ((bits j).toNat : ℤ) * W s t L j := by
  cases L with
  | zero => exact False.elim (Nat.lt_irrefl _ hL)
  | succ n =>
    simpa only [F_zero, prev, mul_zero, zero_mul, add_zero, one_mul,
      deltaLaw, pathLaw, W, Nat.zero_add] using
      deltaLaw_weighted G q s c t δ h₀ ha₀ h₁ ha₁ ht bits (n + 1) 0

end Nullity.Tree
