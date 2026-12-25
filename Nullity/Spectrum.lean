module

public import Nullity.Tree
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Matrix Polynomial

section Bridge

variable {R : Type*} [CommRing R] {m n : Type*} [DecidableEq m] [DecidableEq n]

private def unitRow (i : m) : m → R := fun x => if x = i then 1 else 0

private def cut (A : Matrix m m R) (i : m) := A.updateRow i (unitRow i)

private def bridge (i : m) (j : n) : Matrix m n R :=
  Matrix.of fun x y => if x = i ∧ y = j then -1 else 0

variable [Fintype m] [Fintype n]

private theorem split_row (M : Matrix m m R) (i : m) (u v : m → R)
    (h : M i = u - v) : M.det = (M.updateRow i u).det - (M.updateRow i v).det := by
  have hu : u = M i + v := by rw [h, sub_add_cancel]
  rw [hu, det_updateRow_add, updateRow_eq_self, add_sub_cancel_right]

private theorem det_swapped_rows (M : Matrix m m R) {i j : m} (h : i ≠ j) :
    ((M.updateRow i (unitRow j)).updateRow j (unitRow i)).det =
      -((M.updateRow i (unitRow i)).updateRow j (unitRow j)).det := by
  let D := (M.updateRow i (unitRow i)).updateRow j (unitRow j)
  have e : (M.updateRow i (unitRow j)).updateRow j (unitRow i) =
      D.submatrix (Equiv.swap i j) id := by
    ext x y
    by_cases hx : x = i
    · simp [hx, D, h]
    by_cases hy : x = j
    · simp [hy, D, h]
    simp [D, Equiv.swap_apply_of_ne_of_ne hx hy, hx, hy]
  rw [e, det_permute, Equiv.Perm.sign_swap h]
  simp [D]

private theorem bridge_det (A : Matrix m m R) (B : Matrix n n R) (i : m) (j : n) :
    let M := fromBlocks A (bridge i j) (bridge j i) B
    M.det = A.det * B.det - (cut A i).det * (cut B j).det ∧
    (cut M (.inl i)).det = (cut A i).det * B.det := by
  let M := fromBlocks A (bridge i j) (bridge j i) B
  let a : m ⊕ n := .inl i
  let b : m ⊕ n := .inr j
  let D := fromBlocks A 0 0 B
  let N := M.updateRow a (unitRow b)
  have h₁ : M a = D a - unitRow b := by
    funext x
    cases x <;> simp [M, D, a, b, unitRow, bridge]
    split <;> simp
  have h₂ : N b = D b - unitRow a := by
    funext x
    cases x <;> simp [N, M, D, a, b, unitRow, bridge]
    split <;> simp
  have t₁ : M.updateRow a (D a) = fromBlocks A 0 (bridge j i) B := by
    ext x y
    cases x with
    | inl x => by_cases h : x = i <;> cases y <;> simp [M, D, a, bridge, updateRow_apply, h]
    | inr x => by_cases h : x = j <;> cases y <;> simp [M, D, a, bridge, updateRow_apply, h]
  have t₂ : N.updateRow b (D b) =
      fromBlocks (A.updateRow i 0) (bridge i j |>.map Neg.neg) 0 B := by
    ext x y
    cases x with
    | inl x =>
      by_cases h : x = i <;> cases y <;> simp [N, M, D, a, b, bridge, unitRow, updateRow_apply, h]
      split <;> simp
    | inr x => by_cases h : x = j <;> cases y <;> simp [N, M, D, a, b, bridge, updateRow_apply, h]
  have t₃ : (M.updateRow a (unitRow a)).updateRow b (unitRow b) =
      fromBlocks (cut A i) 0 0 (cut B j) := by
    ext x y
    cases x with
    | inl x => by_cases h : x = i <;> cases y <;> simp [M, a, b, bridge, unitRow, cut, updateRow_apply, h]
    | inr x => by_cases h : x = j <;> cases y <;> simp [M, a, b, bridge, unitRow, cut, updateRow_apply, h]
  have t₄ : cut M a = fromBlocks (cut A i) 0 (bridge j i) B := by
    ext x y
    cases x with
    | inl x => by_cases h : x = i <;> cases y <;> simp [M, a, bridge, unitRow, cut, updateRow_apply, h]
    | inr x => by_cases h : x = j <;> cases y <;> simp [M, a, bridge, cut, updateRow_apply, h]
  have hzero : (A.updateRow i 0).det = 0 :=
    det_eq_zero_of_row_eq_zero i (by simp)
  change M.det = _ ∧ (cut M a).det = _
  constructor
  · rw [split_row M a _ _ h₁, t₁, det_fromBlocks_zero₁₂, split_row N b _ _ h₂,
      t₂, det_fromBlocks_zero₂₁, hzero, zero_mul]
    dsimp only [N]
    rw [det_swapped_rows M (show a ≠ b by simp [a, b]), t₃,
      det_fromBlocks_zero₁₂, zero_sub, neg_neg]
  · rw [t₄, det_fromBlocks_zero₁₂]

end Bridge

open scoped Classical in

private theorem adjacency_entry (a : Tree) (i j : a.V) :
    a.adjacency.charmatrix i j =
    (if i = j then X else 0) - (if a.edge i j then 1 else 0) := by
  simp [adjacency, charmatrix_apply, diagonal_apply, apply_ite (Polynomial.C : ℤ →+* ℤ[X])]

private theorem charmatrix_link (a b : Tree) :
    (adjacency (link a b)).charmatrix = fromBlocks a.adjacency.charmatrix
      (bridge a.root b.root) (bridge b.root a.root) b.adjacency.charmatrix := by
  classical
  apply Matrix.ext
  intro i j
  rw [adjacency_entry]
  change a.V ⊕ b.V at i j
  change (if i = j then (X : ℤ[X]) else 0) - _ = _
  cases i <;> cases j <;>
    simp [adjacency_entry, edge, bridge, and_comm]
  all_goals split <;> simp [*]

private theorem charpoly_pair (a : Tree) :
    a.adjacency.charmatrix.det = a.spec.1 ∧
    (cut a.adjacency.charmatrix a.root).det = a.spec.2 := by
  induction a with
  | tip =>
    let : Subsingleton tip.V := inferInstanceAs (Subsingleton Unit)
    rw [det_eq_elem_of_subsingleton _ tip.root, det_eq_elem_of_subsingleton _ tip.root]
    simp [cut, spec, adjacency, edge, unitRow]
  | link a b ha hb =>
    rw [charmatrix_link]
    have h := bridge_det a.adjacency.charmatrix b.adjacency.charmatrix a.root b.root
    dsimp only at h
    rw [ha.1, hb.1, ha.2, hb.2] at h
    exact h

theorem adjacency_charpoly (a : Tree) : a.adjacency.charpoly = a.spec.1 :=
  (charpoly_pair a).1

private theorem det_cut {m : Type} [DecidableEq m] [Fintype m] {R : Type*} [CommRing R]
    (M : Matrix m m R) (i : m) :
    (cut M i).det = (M.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val).det := by
  let e := Equiv.subtypeNeSumPUnit i
  let f := (Subtype.val : {x // x ≠ i} → m)
  have eq : (cut M i).submatrix e e =
      fromBlocks (M.submatrix f f) (Matrix.of fun x _ => M x.val i) 0
        (1 : Matrix Unit Unit R) := by
    apply Matrix.ext
    rintro (x | ⟨⟩) (y | ⟨⟩)
    · change (M.updateRow i (unitRow i)) x.val y.val = M x.val y.val
      rw [updateRow_ne x.property]
    · change (M.updateRow i (unitRow i)) x.val i = M x.val i
      rw [updateRow_ne x.property]
    · change (M.updateRow i (unitRow i)) i y.val = 0
      simp [unitRow, y.property]
    · change (M.updateRow i (unitRow i)) i i = (1 : Matrix Unit Unit R) () ()
      simp [unitRow]
  rw [← det_submatrix_equiv_self e (cut M i), eq, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem delete_root_charpoly (a : Tree) :
    (a.adjacency.submatrix (Subtype.val : {x // x ≠ a.root} → a.V) Subtype.val).charpoly =
      a.spec.2 := by
  rw [charpoly, charmatrix_submatrix _ Subtype.val_injective, ← det_cut, (charpoly_pair a).2]

theorem card_V (a : Tree) : Fintype.card a.V = a.size := by
  induction a with
  | tip => exact Fintype.card_unit
  | link a b ha hb =>
    change Fintype.card (a.V ⊕ b.V) = a.size + b.size
    rw [Fintype.card_sum, ha, hb]

theorem graph_adjacency (a : Tree) [DecidableRel a.graph.Adj] :
    a.graph.adjMatrix ℤ = a.adjacency := by
  ext x y
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : a.graph.Adj x y
  · rw [ite_eq_left h]
    exact (ite_eq_left (show a.edge x y from h)).symm
  · rw [ite_eq_right h]
    exact (ite_eq_right (show ¬a.edge x y from h)).symm

private theorem reach_root (a : Tree) : ∀ x, a.graph.Reachable x a.root := by
  induction a with
  | tip =>
    intro x
    change Unit at x
    cases x
    exact SimpleGraph.Reachable.refl _
  | link a b ha hb =>
    let L : a.graph →g (a.link b).graph := ⟨Sum.inl, by
      intro x y h
      exact h⟩
    let R : b.graph →g (a.link b).graph := ⟨Sum.inr, by
      intro x y h
      exact h⟩
    have e : (a.link b).graph.Adj (R b.root) (L a.root) := ⟨rfl, rfl⟩
    intro x
    change a.V ⊕ b.V at x
    cases x with
    | inl x => exact (ha x).map L
    | inr x => exact ((hb x).map R).trans e.reachable

open scoped Classical in

private def arc (a : Tree) (x y : a.V) : ℕ := if a.edge x y then 1 else 0

private theorem count_darts (a : Tree) :
    (∑ x, ∑ y, a.arc x y) + 2 = 2 * a.size := by
  induction a with
  | tip => simp [arc, edge, size]
  | link a b ha hb =>
    let c : a.V ⊕ b.V → a.V ⊕ b.V → ℕ := (a.link b).arc
    have hl (x : a.V) (y : b.V) : c (.inl x) (.inr y) =
        if x = a.root then if y = b.root then 1 else 0 else 0 := by
      by_cases h : x = a.root <;> by_cases k : y = b.root <;> simp [c, arc, edge, h, k]
    have hr (y : b.V) (x : a.V) : c (.inr y) (.inl x) =
        if y = b.root then if x = a.root then 1 else 0 else 0 := by
      by_cases h : x = a.root <;> by_cases k : y = b.root <;> simp [c, arc, edge, h, k]
    have hll (x y : a.V) : c (.inl x) (.inl y) = a.arc x y := rfl
    have hrr (x y : b.V) : c (.inr x) (.inr y) = b.arc x y := rfl
    change (∑ x : a.V ⊕ b.V, ∑ y : a.V ⊕ b.V, c x y) + 2 = 2 * (a.size + b.size)
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, hl, hr, hll, hrr]
    simp [Finset.sum_ite_irrel]
    omega

theorem graph_isTree (a : Tree) : a.graph.IsTree := by
  classical
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · have : Nonempty a.V := ⟨a.root⟩
    exact ⟨fun x y => (reach_root a x).trans (reach_root a y).symm⟩
  · have h := SimpleGraph.two_mul_card_edgeFinset a.graph
    have hd := count_darts a
    have h₂ := Finset.sum_boole (R := ℕ)
      (fun (x, y) => a.graph.Adj x y) Finset.univ
    rw [Nat.cast_id, Fintype.sum_prod_type] at h₂
    rw [← h₂] at h
    change 2 * a.graph.edgeFinset.card = ∑ x, ∑ y, a.arc x y at h
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_V, SimpleGraph.card_edgeSet]
    omega

end Nullity.Tree
