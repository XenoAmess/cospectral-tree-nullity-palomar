module

public import Nullity.Multiply
public import Nullity.Mean

@[expose] public section

noncomputable section

namespace Nullity.Tree

theorem cap_size (b : Bool) : (cap b).size = 12 := by
  simp [cap, size, twin_size]

theorem back_size (d : ℕ → Bool) (L : ℕ) (hL : 0 < L) : (back d L).size = 12 * L :=
  spine_size cap 12 cap_size d L hL

theorem back_spec (d : ℕ → Bool) (L : ℕ) :
    (back d L).spec = (back (fun _ => false) L).spec :=
  spine_spec cap (by simp [cap, spec, twin_spec]) d L

theorem back_law (q : ℤ) (d : ℕ → Bool) (L : ℕ) :
    law q (back d L) = law q (back (fun _ => false) L) := by
  have hc (b : Bool) : law q (cap b) = law q (cap false) := by
    cases b <;> simp [cap, law, twin_law]
  unfold back
  induction L generalizing d with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact hc (d 0)
    | succ j => rw [spine, spine, law, law, hc (d 0), ih]

private theorem back_child (d : ℕ → Bool) (n : ℕ) (u : Tree) :
    u ∈ (back d (n + 1)).children ↔
      u = twin (d 0) ∨ (0 < n ∧ u = back (fun i => d (i + 1)) n) := by
  cases n <;> simp [back, spine, children, cap]

theorem back_rooted (d e : ℕ → Bool) (L : ℕ) (h : RootIso (back d L) (back e L)) :
    ∀ i < L, d i = e i := by
  induction L generalizing d e with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero =>
      obtain ⟨v, hv, hv'⟩ := h.child ((back_child d n (twin (d 0))).mpr (Or.inl rfl))
      rcases (back_child e n v).mp hv with rfl | ⟨hn, rfl⟩
      · exact twin_unique hv'
      · have hs := hv'.size_eq
        rw [twin_size, back_size _ _ hn] at hs
        omega
    | succ j =>
      have hn : 0 < n := by omega
      obtain ⟨v, hv, hv'⟩ := h.child ((back_child d n _).mpr (Or.inr ⟨hn, rfl⟩))
      rcases (back_child e n v).mp hv with rfl | ⟨_, rfl⟩
      · have hs := hv'.size_eq
        rw [back_size _ _ hn, twin_size] at hs
        omega
      · exact ih _ _ hv' j (by omega)

end Nullity.Tree
