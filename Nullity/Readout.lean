module

public import Nullity.Back
public import Nullity.Tail

@[expose] public section

noncomputable section

namespace Nullity.Tree

theorem front_back_size (x d : ℕ → Bool) (L : ℕ) (hL : 0 < L) (n : ℕ) :
    (front shrub x (back d L) n).size = 10 * n + 12 * L := by
  induction n generalizing x with
  | zero => simpa [front] using back_size d L hL
  | succ n ih =>
    rw [front, size, shrub_size, ih]
    omega

theorem front_back_rooted (x d e : ℕ → Bool) (L : ℕ) (hL : 0 < L) (n : ℕ)
    (h : RootIso (front shrub x (back d L) n) (front shrub x (back e L) n)) :
    ∀ i < L, d i = e i := by
  induction n generalizing x with
  | zero => exact back_rooted d e L h
  | succ n ih =>
    obtain ⟨v, hv, hv'⟩ := h.child
      (u := front shrub (fun i => x (i+1)) (back d L) n) (by simp [front, children])
    simp [front, children, shrub] at hv
    rcases hv with rfl | rfl
    · have hs := hv'.size_eq
      rw [front_back_size _ _ _ hL, sch_size] at hs
      omega
    · exact ih _ hv'

end Nullity.Tree
