module

public import Nullity.Spine
public import Nullity.Limbs
public import Nullity.Branches
public import Nullity.Rooted

@[expose] public section

noncomputable section

namespace Nullity.Tree

theorem mixed_size (x d : ℕ → Bool) (L : ℕ) (hL : 0 < L) :
    (mixed x d L).size = 21 * L := by
  induction L generalizing x d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [mixed, cell_size]
    | succ j =>
      rw [mixed, size, cell_size, ih _ _ (Nat.succ_pos _)]
      omega

theorem mixed_spec (x d : ℕ → Bool) (L : ℕ) :
    (mixed x d L).spec = (spine (fun b => cell b false) x L).spec := by
  have hc (b c : Bool) : (cell b c).spec = (cell b false).spec := by
    cases c <;> simp [cell, spec, twin_spec]
  induction L generalizing x d with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact hc (x 0) (d 0)
    | succ j => rw [mixed, spine, spec, spec, hc (x 0) (d 0), ih]

theorem mixed_law (q : ℤ) (x d : ℕ → Bool) (L : ℕ) :
    law q (mixed x d L) = law q (spine (fun b => cell b false) x L) := by
  have hc (b c : Bool) : law q (cell b c) = law q (cell b false) := by
    cases c <;> simp [cell, law, twin_law]
  induction L generalizing x d with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact hc (x 0) (d 0)
    | succ j => rw [mixed, spine, law, law, hc (x 0) (d 0), ih]

private theorem twin_distinct (h : RootIso (twin false) (twin true)) : False := by
  obtain ⟨v, hv, hv'⟩ := h.child (u := path 2) (by simp [twin, children])
  simp [twin, children] at hv
  rcases hv with rfl | rfl
  · obtain ⟨u, hu, hu'⟩ := hv'.child (u := path 1) (by simp [path, children])
    simp [children] at hu
    subst u
    exact absurd hu'.size_eq (by decide)
  · exact absurd hv'.size_eq (by decide)

theorem twin_unique {b c : Bool} (h : RootIso (twin b) (twin c)) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (twin_distinct h).elim
  · exact (twin_distinct h.symm).elim
  · rfl

private theorem mixed_child (x d : ℕ → Bool) (n : ℕ) (u : Tree) :
    u ∈ (mixed x d (n + 1)).children ↔
      u = sch (x 0) ∨ u = twin (d 0) ∨
        (0 < n ∧ u = mixed (fun i => x (i + 1)) (fun i => d (i + 1)) n) := by
  cases n <;> simp [mixed, children, cell]

theorem mixed_rooted (x d e : ℕ → Bool) (L : ℕ) (h : RootIso (mixed x d L) (mixed x e L)) :
    ∀ i < L, d i = e i := by
  induction L generalizing x d e with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero =>
      obtain ⟨v, hv, hv'⟩ := h.child ((mixed_child x d n (twin (d 0))).mpr (Or.inr (Or.inl rfl)))
      rcases (mixed_child x e n v).mp hv with rfl | rfl | ⟨hn, rfl⟩
      · have hs := hv'.size_eq
        rw [twin_size, sch_size] at hs
        omega
      · exact twin_unique hv'
      · have hs := hv'.size_eq
        rw [twin_size, mixed_size _ _ n hn] at hs
        omega
    | succ j =>
      have hn : 0 < n := by omega
      obtain ⟨v, hv, hv'⟩ := h.child ((mixed_child x d n _).mpr (Or.inr (Or.inr ⟨hn, rfl⟩)))
      rcases (mixed_child x e n v).mp hv with rfl | rfl | ⟨_, rfl⟩
      · have hs := hv'.size_eq
        rw [mixed_size _ _ n hn, sch_size] at hs
        omega
      · have hs := hv'.size_eq
        rw [mixed_size _ _ n hn, twin_size] at hs
        omega
      · exact ih _ _ _ hv' j (by omega)

end Nullity.Tree
