module

public import Nullity.Spectrum
public import Nullity.Chain

@[expose] public section

namespace Nullity.Tree

open scoped Classical

private noncomputable def deg (a : Tree) (v : a.V) : ℕ :=
  ∑ w, if a.edge v w then 1 else 0

private theorem graph_degree (a : Tree) (v : a.V) : a.graph.degree v = deg a v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  change Fintype.card {w // a.edge v w} = _
  rw [Fintype.card_subtype, deg, Finset.sum_boole, Nat.cast_id]

private theorem deg_left (a b : Tree) (v : a.V) :
    (link a b).deg (.inl v) = a.deg v + if v = a.root then 1 else 0 := by
  unfold deg
  erw [Fintype.sum_sum_type (α₁ := a.V) (α₂ := b.V)]
  by_cases h : v = a.root <;> simp [edge, h, -Finset.sum_boole]
  rfl

private theorem deg_right (a b : Tree) (v : b.V) :
    (link a b).deg (.inr v) = b.deg v + if v = b.root then 1 else 0 := by
  unfold deg
  erw [Fintype.sum_sum_type (α₁ := a.V) (α₂ := b.V)]
  by_cases h : v = b.root <;> simp [edge, h, add_comm, -Finset.sum_boole]
  rfl

private theorem fits_correct (a : Tree) (d : ℕ) (h : fits a d = true) (v : a.V) :
    a.deg v + (if v = a.root then d else 0) ≤ 3 := by
  induction a generalizing d with
  | tip =>
    have hv : v = tip.root := Subsingleton.elim (α := Unit) _ _
    rw [ite_eq_left hv]
    simpa [deg, edge, fits] using h
  | link a b ha hb =>
    rw [fits, Bool.and_eq_true] at h
    change a.V ⊕ b.V at v
    cases v with
    | inl v =>
      specialize ha (d+1) h.1 v
      rw [deg_left]
      change _ + (if (Sum.inl v : a.V ⊕ b.V) = .inl a.root then d else 0) ≤ 3
      by_cases hv : v = a.root <;> simp [hv, add_assoc, add_comm] at ha ⊢ <;> exact ha
    | inr v =>
      specialize hb 1 h.2 v
      rw [deg_right]
      simpa [root] using hb

theorem degree_of_fits (a : Tree) (d : ℕ) (h : fits a d = true) (v : a.V) :
    a.graph.degree v ≤ 3 := by
  rw [graph_degree]
  exact (Nat.le_add_right _ _).trans (fits_correct a d h v)

private theorem chain_fits (b : Bool) (k : ℕ) : fits (chain b k) 1 = true := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih =>
    rw [chain, fits, Bool.and_eq_true]
    exact ⟨by cases b <;> rfl, ih⟩

theorem chain_degree (b : Bool) (k : ℕ) :
    ∀ v : (chain b k).V, (chain b k).graph.degree v ≤ 3 :=
  degree_of_fits _ _ (chain_fits b k)

end Nullity.Tree
