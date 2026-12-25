module

public import Nullity.Limbs
public import Nullity.Branches

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

theorem pathChi_one : pathChi 1 = X := rfl

theorem pathChi_step (n : ℕ) :
    pathChi (n + 2) = X * pathChi (n + 1) - pathChi n := by
  cases n <;> simp [pathChi, path, spec]

theorem sch_delete (b : Bool) :
    (sch b).spec.2 = X^8 - 6*X^6 + 10*X^4 - 4*X^2 := by
  cases b <;> simp only [sch, path, spec] <;> ring

variable (q : ℤ)

theorem branchLaw_link (H G : Tree) :
    branchLaw q (link H G) =
      branchLaw q H * (law q G).1 +
      (C q - C (q - 1) * X) * (law q H).2 * (law q G).2 := by
  simp only [branchLaw, law, map_sub, map_one]
  ring

theorem pathP_one : pathP q 1 = C (q - 1) + X := rfl

theorem pathP_step (n : ℕ) :
    pathP q (n + 2) = C (q - 1) * pathP q (n + 1) + C q * pathP q n := by
  cases n <;> simp only [pathP, path, law, map_sub, map_one] <;> ring

theorem pathU_one : (law q (path 0)).2 = 1 := rfl

theorem pathU_step (n : ℕ) :
    (law q (path (n + 1))).2 = branchLaw q (path n) := by
  simp [path, law, branchLaw]

theorem pathC_step (n : ℕ) :
    branchLaw q (path (n + 1)) = C (q - 1) * pathP q (n + 1) +
      (C q - C (q - 1) * X) * (law q (path n)).2 := by
  rw [path, branchLaw_link, pathP]
  simp [branchLaw, law]

theorem deleteLaw_eq (H : Tree) :
    C q * deleteLaw q H =
      X * (law q H).1 + (1 - X) * (C q + X) * (law q H).2 := by
  induction H with
  | tip =>
    simp only [deleteLaw, children, Multiset.map_zero, Multiset.prod_zero, law, map_sub, map_one]
    ring
  | link H G ih _ =>
    have h : deleteLaw q (link H G) = deleteLaw q H * (law q G).1 := by
      simp [deleteLaw, children, Multiset.prod_add]
    rw [h, ← mul_assoc, ih, law]
    ring

theorem active_eq_of_delete {H G : Tree} (hp : (law q H).1 = (law q G).1)
    (hd : deleteLaw q H = deleteLaw q G) : (law q H).2 = (law q G).2 := by
  have ha : (1 - X : ℤ[X]) ≠ 0 := by
    intro h
    have ht := congrArg (fun p : ℤ[X] => p.coeff 1) (sub_eq_zero.mp h)
    simp [coeff_one, coeff_X] at ht
  have hb : C q + X ≠ 0 := by
    intro h
    have ht := congrArg (fun p : ℤ[X] => p.coeff 1) (eq_neg_of_add_eq_zero_left h)
    rw [coeff_C] at ht
    simp [coeff_X] at ht
  have he := deleteLaw_eq q H
  rw [hd, deleteLaw_eq, hp] at he
  exact mul_left_cancel₀ (mul_ne_zero ha hb) (add_left_cancel he.symm)

theorem twin_deleteLaw (b : Bool) :
    deleteLaw q (twin b) = pathP q 3 *
      (law q (link (link (link tip tip) tip) (path 3))).1 := by
  cases b <;> simp only [deleteLaw, children, twin, pathP, path, law, Multiset.map_add,
    Multiset.map_zero, Multiset.map_singleton, Multiset.prod_add, Multiset.prod_zero,
    Multiset.prod_singleton] <;> ring

theorem sch_E_two :
    (law q (link (path 1) (path 1))).1 =
      (pathP q 2)^2 + (1 - X) * (C q + X) * (C (q - 1))^2 := by
  simp only [pathP, path, law]
  ring

theorem sch_products :
    (law q (sch false)).2 = C (q - 1) *
      (branchLaw q (path 1) * pathP q 5 +
        (C q - C (q - 1) * X) * C (q - 1) * (law q (path 4)).2) ∧
    (law q (sch true)).2 = branchLaw q (path 2) *
      (C (q - 1) * (law q (link (path 1) (path 1))).1 +
        (C q - C (q - 1) * X) * C (q - 1) * branchLaw q (path 1)) := by
  simp only [sch, branchLaw, pathP, path, law, map_sub, map_one]
  constructor <;> ring

end Nullity.Tree
