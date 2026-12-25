module

public import Nullity.Spine
public import Nullity.Bits

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial Nullity.Weights

private def leftFactor (q : ℤ) (H : Tree) := (law q H).1 - X * (law q H).2

private def rightFactor (q : ℤ) (H R : Tree) :=
  (X * (law q R).1 + ((1-X)*(C q+X)) * (law q R).2) * (law q H).2

private theorem front_law (G : Bool → Tree) (q : ℤ) (x : ℕ → Bool)
    (H : Tree) (n : ℕ) (hn : 0 < n) :
    law q (front G x H (n+1)) =
      let u := leftFactor q H
      let v := rightFactor q H (G (x n))
      let a := law q (spine G x (n+1))
      let b := law q (spine G x n)
      (u*a.1+v*b.1, u*a.2+v*b.2) := by
  induction n generalizing x with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [front, spine, law, leftFactor, rightFactor, Nat.zero_add]
      apply Prod.ext <;> dsimp <;> ring
    | succ k =>
      rw [front, law, ih (fun i => x (i+1)) (Nat.succ_pos _)]
      simp only [spine, law]
      apply Prod.ext <;> dsimp <;> ring

private theorem spine_constant (G : Bool → Tree) (q s c : ℤ)
    (h₀ : ∀ b, ((law q (G b)).1).coeff 0 = s)
    (ha₀ : ∀ b, ((law q (G b)).2).coeff 0 = c)
    (x : ℕ → Bool) (n : ℕ) :
    (law q (spine G x n)).1.coeff 0 = (law q (spine G (fun _ => false) n)).1.coeff 0 ∧
    (law q (spine G x n)).2.coeff 0 = (law q (spine G (fun _ => false) n)).2.coeff 0 := by
  induction n generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases n with
    | zero => simp only [spine, h₀, ha₀, and_self]
    | succ n =>
      obtain ⟨hp, hu⟩ := ih (fun i => x (i+1))
      simp only [spine, law, coeff_add, coeff_sub, mul_coeff_zero, h₀, ha₀, hp, hu, and_self]

private theorem bits_short (s t : ℤ) (m : ℕ) (b : Fin m → Bool) :
    ∑ j ∈ Finset.range (4*m), ((bits m b j).toNat : ℤ) * W s t (4*m) j =
      ∑ j : Fin m, W s t (4*m) (2*j.val + (b j).toNat) := by
  let f : Fin m → ℕ := fun j => 2 * j.val + (b j).toNat
  have hinj : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    have hi := (b i).toNat_le
    have hj := (b j).toNat_le
    omega
  have hsub : Finset.univ.image f ⊆ Finset.range (4*m) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range]
    dsimp [f]
    have := (b j).toNat_le
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj.injOn]
  · apply Finset.sum_congr rfl
    intro j hj
    have he : bits m b (f j) = true :=
      decide_eq_true (Finset.mem_image_of_mem f hj)
    simp [he, f]
  · intro i _ hi
    have he : bits m b i = false := decide_eq_false hi
    simp [he]

theorem front_coeff (G : Bool → Tree) (q s c t δ : ℤ)
    (h₀ : ∀ b, ((law q (G b)).1).coeff 0 = s)
    (ha₀ : ∀ b, ((law q (G b)).2).coeff 0 = c)
    (h₁ : ((law q (G true)).1).coeff 1 - ((law q (G false)).1).coeff 1 = δ)
    (ha₁ : ((law q (G true)).2).coeff 1 = ((law q (G false)).2).coeff 1)
    (ht : t = q * c ^ 2) (H : Tree) (m : ℕ) (b : Fin m → Bool) :
    (law q (front G (bits m b) H (4*m+1))).1.coeff 1 -
      (law q (front G (fun _ => false) H (4*m+1))).1.coeff 1 =
      δ * ((law q H).1.coeff 0 * encode s t m b +
        q*c*(law q H).2.coeff 0 * ∑ j : Fin m, W s t (4*m) (2*j.val+(b j).toNat)) := by
  by_cases hm : m = 0
  · subst m
    have hz : bits 0 b = (fun _ => false) :=
      funext (fun i => bits_after 0 b i (by omega))
    simp [hz, encode]
  have hn : 0 < 4*m := by omega
  have hf := spine_coeff G q s c t δ h₀ ha₀ h₁ ha₁ ht (bits m b) (4*m+1) (by omega)
  have hg := spine_coeff G q s c t δ h₀ ha₀ h₁ ha₁ ht (bits m b) (4*m) hn
  rw [bits_sum, sub_eq_iff_eq_add] at hf
  rw [bits_short, sub_eq_iff_eq_add] at hg
  have hv : (rightFactor q H (G false)).coeff 0 = q*c*(law q H).2.coeff 0 := by
    simp [rightFactor, mul_coeff_zero, ha₀]
  have hu : (leftFactor q H).coeff 0 = (law q H).1.coeff 0 := by
    simp [leftFactor]
  rw [front_law G q (bits m b) H (4*m) hn, front_law G q (fun _ => false) H (4*m) hn,
    bits_after m b (4*m) (by omega)]
  simp only [coeff_add, mul_coeff_one, hf, hg, hu, hv,
    (spine_constant G q s c h₀ ha₀ (bits m b) (4*m+1)).1,
    (spine_constant G q s c h₀ ha₀ (bits m b) (4*m)).1]
  ring

end Nullity.Tree
