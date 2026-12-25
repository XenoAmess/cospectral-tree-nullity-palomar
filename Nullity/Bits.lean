module

public import Nullity.Continuant

@[expose] public section

namespace Nullity.Weights

theorem bits_pair (m : ℕ) (b : Fin m → Bool) (j : Fin m) (k : Bool) :
    bits m b (2 * j.val + k.toNat) = true ↔ k = b j := by
  simp only [bits, decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨i, _, h⟩
    have hi := (b i).toNat_le
    have hk := k.toNat_le
    have he : i = j := by omega
    subst i
    cases k <;> cases hv : b j <;> simp_all
  · rintro rfl
    exact ⟨j, Finset.mem_univ j, rfl⟩

theorem bits_after (m : ℕ) (b : Fin m → Bool) (i : ℕ) (hi : 2 * m ≤ i) :
    bits m b i = false := by
  apply decide_eq_false
  intro h
  obtain ⟨j, _, h⟩ := Finset.mem_image.mp h
  have := (b j).toNat_le
  omega

theorem bits_sum (s t : ℤ) (m : ℕ) (b : Fin m → Bool) :
    ∑ j ∈ Finset.range (4 * m + 1), ((bits m b j).toNat : ℤ) * W s t (4 * m + 1) j =
      encode s t m b := by
  let f : Fin m → ℕ := fun j => 2 * j.val + (b j).toNat
  have hinj : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    have hi := (b i).toNat_le
    have hj := (b j).toNat_le
    omega
  have hsub : Finset.univ.image f ⊆ Finset.range (4 * m + 1) := by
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

end Nullity.Weights
