module

public import Nullity.Dominance
public import Nullity.Multiply
public import Nullity.Multiplicity

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial Nullity.Weights

theorem family_size (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    Fintype.card (family m b d).V = 21*(4*m+1) := by
  rw [card_V, family, mixed_size _ _ _ (by omega)]

theorem family_cospectral (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    (family m b d).adjacency.charpoly = (signal m (fun _ => false)).adjacency.charpoly := by
  rw [adjacency_charpoly, adjacency_charpoly, family, mixed_spec]
  exact congrArg Prod.fst (signal_spec m b)

theorem family_multiplicity (m : ℕ) (b : Fin m → Bool) :
    ∃ s : Finset (Fin (4*m+1) → Bool), 2^(4*m+1) ≤ 21*(4*m+1)*s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (family m b i) (family m b j) → i = j := by
  have hr : ∀ i j, RootIso (family m b i) (family m b j) → i = j := by
    intro i j hij
    funext l
    simpa [l.isLt] using mixed_rooted _ _ _ _ hij l.val l.isLt
  have hs : ∀ i, (family m b i).size = 21*(4*m+1) := by
    intro i
    rw [← card_V, family_size]
  simpa [Fintype.card_fun] using many_unrooted (family m b) _ hs hr

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem family_law (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    distribution K (family m b d) = distribution K (signal m b) := by
  rw [distribution_eq, distribution_eq, family, mixed_law]
  rfl

theorem family_separation (m : ℕ) (b b' : Fin m → Bool) (d d' : Fin (4*m+1) → Bool) :
    (distribution K (family m b d)).coeff 1 = (distribution K (family m b' d')).coeff 1
      ↔ b = b' := by
  rw [family_law, family_law, distribution_eq, distribution_eq]
  exact (signal_injective _ (field_size K) m).eq_iff

theorem family_distribution_iff (m : ℕ) (b b' : Fin m → Bool) (d d' : Fin (4*m+1) → Bool) :
    distribution K (family m b d) = distribution K (family m b' d') ↔ b = b' := by
  refine ⟨fun h => (family_separation K m b b' d d').mp (congrArg (fun p => p.coeff 1) h), ?_⟩
  rintro rfl
  rw [family_law, family_law]

theorem family_count (m : ℕ) :
    Fintype.card (Fin m → Bool) = 2^m := by simp

end Nullity.Tree
