module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Finite-Field Nullity Distributions of Cospectral Trees
The paper is at https://doi.org/10.5281/zenodo.25619329.
The two combined statements are in the Main section. The integer n in plane n
is the number of edges. The parameter K always denotes the diagonal field. -/
@[expose] public section
noncomputable section
-- Nullity.Tree
namespace Nullity
inductive Tree where
  | tip
  | link (a b : Tree)
  deriving Repr, DecidableEq
namespace Tree
def size : Tree → ℕ
  | tip => 1
  | link a b => size a + size b
def V : Tree → Type
  | tip => Unit
  | link a b => Sum a.V b.V
instance instDec (a : Tree) : DecidableEq a.V := by
  induction a with
  | tip => exact inferInstanceAs (DecidableEq Unit)
  | link a b ha hb =>
    letI : DecidableEq a.V := ha
    letI : DecidableEq b.V := hb
    exact inferInstanceAs (DecidableEq (Sum a.V b.V))
instance instFin (a : Tree) : Fintype a.V := by
  induction a with
  | tip => exact inferInstanceAs (Fintype Unit)
  | link a b ha hb =>
    letI : Fintype a.V := ha
    letI : Fintype b.V := hb
    exact inferInstanceAs (Fintype (Sum a.V b.V))
def root : (a : Tree) → a.V
  | tip => ()
  | link a _ => Sum.inl a.root
def edge : (a : Tree) → a.V → a.V → Prop
  | tip, _, _ => False
  | link a b, i, j => match (i : Sum a.V b.V), (j : Sum a.V b.V) with
    | .inl x, .inl y => a.edge x y
    | .inr x, .inr y => b.edge x y
    | .inl x, .inr y => x = a.root ∧ y = b.root
    | .inr y, .inl x => x = a.root ∧ y = b.root
open Polynomial
def spec : Tree → ℤ[X] × ℤ[X]
  | tip => (X, 1)
  | link a b =>
    ((spec a).1 * (spec b).1 - (spec a).2 * (spec b).2, (spec a).2 * (spec b).1)
def law (q : ℤ) : Tree → ℤ[X] × ℤ[X]
  | tip => (C (q - 1) + X, 1)
  | link a b =>
    let (p, u) := law q a
    let (r, v) := law q b
    (p*r + ((1-X)*(C q+X))*u*v, u*(r-X*v))
end Tree
end Nullity
-- Nullity.Continuant
namespace Nullity.Weights
def F (s t : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => s
  | n + 2 => s * F s t (n + 1) + t * F s t n
variable (s t : ℤ)
theorem F_zero : F s t 0 = 1 := by sorry
theorem F_one : F s t 1 = s := by sorry
theorem F_step (n : ℕ) : F s t (n + 2) = s * F s t (n + 1) + t * F s t n := by sorry
def W (L j : ℕ) : ℤ := F s t j * F s t (L - 1 - j)
def encode (m : ℕ) (b : Fin m → Bool) : ℤ :=
  ∑ j : Fin m, W s t (4 * m + 1) (2 * j.val + (b j).toNat)
end Nullity.Weights
-- Nullity.Spine
namespace Nullity.Tree
open Polynomial Nullity.Weights
def spine (G : Bool → Tree) (bits : ℕ → Bool) : ℕ → Tree
  | 0 => tip
  | 1 => G (bits 0)
  | n + 2 => link (G (bits 0)) (spine G (fun i => bits (i + 1)) (n + 1))
theorem spine_spec (G : Bool → Tree) (h : (G true).spec = (G false).spec)
    (bits : ℕ → Bool) (L : ℕ) :
    (spine G bits L).spec = (spine G (fun _ => false) L).spec := by sorry
theorem spine_size (G : Bool → Tree) (n : ℕ) (h : ∀ b, (G b).size = n) (bits : ℕ → Bool) (L : ℕ) (hL : 0 < L) : (spine G bits L).size = n * L := by sorry
theorem spine_coeff (G : Bool → Tree) (q s c t δ : ℤ)
    (h₀ : ∀ b, ((law q (G b)).1).coeff 0 = s)
    (ha₀ : ∀ b, ((law q (G b)).2).coeff 0 = c)
    (h₁ : ((law q (G true)).1).coeff 1 - ((law q (G false)).1).coeff 1 = δ)
    (ha₁ : ((law q (G true)).2).coeff 1 = ((law q (G false)).2).coeff 1)
    (ht : t = q * c ^ 2) (bits : ℕ → Bool) (L : ℕ) (hL : 0 < L) :
    ((law q (spine G bits L)).1).coeff 1 -
      ((law q (spine G (fun _ => false) L)).1).coeff 1 =
      δ * ∑ j ∈ Finset.range L, ((bits j).toNat : ℤ) * W s t L j := by sorry
end Nullity.Tree
-- Nullity.Limbs
namespace Nullity.Tree
open Polynomial
def path : ℕ → Tree
  | 0 => tip
  | n + 1 => link tip (path n)
def sch : Bool → Tree
  | false => link (link tip tip) (link (link tip tip) (path 4))
  | true => link (link tip (path 2)) (link tip (link (link tip tip) (path 1)))
def twin : Bool → Tree
  | false => link (link tip (path 2)) (link (link tip tip)
      (link tip (link tip (link (link tip tip) tip))))
  | true => link (link tip (link (link tip tip) tip)) (link tip
      (link (link tip tip) (path 3)))
def cell (b d : Bool) := link (link tip (sch b)) (twin d)
def factor (q : ℤ) : ℤ := q^2 * (q-1) * (q^2-q+1)
theorem sch_size (b : Bool) : (sch b).size = 9 := by sorry
theorem twin_size (b : Bool) : (twin b).size = 11 := by sorry
theorem cell_size (b d : Bool) : (cell b d).size = 21 := by sorry
theorem sch_spec : (sch true).spec = (sch false).spec := by sorry
theorem twin_spec : (twin true).spec = (twin false).spec := by sorry
theorem sch_law (q : ℤ) : (law q (sch true)).1 = (law q (sch false)).1 ∧ (law q (sch true)).2 - (law q (sch false)).2 = -C (factor q) * X := by sorry
theorem twin_law (q : ℤ) : law q (twin true) = law q (twin false) := by sorry
end Nullity.Tree
-- Nullity.Branches
namespace Nullity.Tree
def RootIso (a b : Tree) : Prop :=
  ∃ e : a.V ≃ b.V, e a.root = b.root ∧
    ∀ i j, a.edge i j ↔ b.edge (e i) (e j)
def children : Tree → Multiset Tree
  | tip => 0
  | link a b => a.children + {b}
theorem RootIso.symm {a b : Tree} (h : RootIso a b) : RootIso b a := by sorry
theorem card_vertices (a : Tree) : Fintype.card a.V = a.size := by sorry
theorem RootIso.size_eq {a b : Tree} (h : RootIso a b) : a.size = b.size := by sorry
end Nullity.Tree
-- Nullity.Rooted
namespace Nullity.Tree
theorem RootIso.child {a b u : Tree} (h : RootIso a b) (hu : u ∈ a.children) : ∃ v ∈ b.children, RootIso u v := by sorry
end Nullity.Tree
-- Nullity.Multiply
namespace Nullity.Tree
def mixed (x d : ℕ → Bool) : ℕ → Tree
  | 0 => tip
  | 1 => cell (x 0) (d 0)
  | n + 2 => link (cell (x 0) (d 0))
      (mixed (fun i => x (i + 1)) (fun i => d (i + 1)) (n + 1))
theorem mixed_size (x d : ℕ → Bool) (L : ℕ) (hL : 0 < L) : (mixed x d L).size = 21 * L := by sorry
theorem mixed_spec (x d : ℕ → Bool) (L : ℕ) : (mixed x d L).spec = (spine (fun b => cell b false) x L).spec := by sorry
theorem mixed_law (q : ℤ) (x d : ℕ → Bool) (L : ℕ) : law q (mixed x d L) = law q (spine (fun b => cell b false) x L) := by sorry
theorem twin_unique {b c : Bool} (h : RootIso (twin b) (twin c)) : b = c := by sorry
theorem mixed_rooted (x d e : ℕ → Bool) (L : ℕ) (h : RootIso (mixed x d L) (mixed x e L)) : ∀ i < L, d i = e i := by sorry
end Nullity.Tree
-- Nullity.Mean
namespace Nullity.Tree
open Polynomial
def shrub (b : Bool) : Tree := link tip (sch b)
def bouquet (b : Bool) : ℕ → Tree
  | 0 => tip
  | k + 1 => link (bouquet b k) (shrub b)
def mean (q : ℤ) (a : Tree) : ℝ :=
  (((derivative (law q a).1).eval 1 : ℤ) : ℝ) / (q : ℝ)^a.size
def gap (q : ℤ) : ℝ := (factor q : ℝ) * ((q : ℝ)+1) / (q : ℝ)^10
theorem shrub_size (b : Bool) : (shrub b).size = 10 := by sorry
theorem gap_pos (q : ℤ) (hq : 2 ≤ q) : 0 < gap q := by sorry
theorem law_eval_one (q : ℤ) (a : Tree) : (law q a).1.eval 1 = q^a.size := by sorry
theorem active_eval_bounds (q : ℤ) (hq : 2 ≤ q) (a : Tree) : 0 ≤ (law q a).2.eval 1 ∧ q * (law q a).2.eval 1 ≤ q^a.size := by sorry
theorem shrub_mean_sub (q : ℤ) : mean q (shrub true) - mean q (shrub false) = gap q := by sorry
def correction (q : ℤ) (a : Tree) : ℝ :=
  ((q : ℝ)+1) * (((law q a).2.eval 1 : ℤ) : ℝ) / (q : ℝ)^a.size
theorem corrected_mean_link (q : ℤ) (hq : 2 ≤ q) (a b : Tree) :
    mean q (link a b) - correction q (link a b) = mean q a - correction q a + mean q b := by sorry
end Nullity.Tree
-- Nullity.Back
namespace Nullity.Tree
def cap (b : Bool) := link tip (twin b)
abbrev back (d : ℕ → Bool) (L : ℕ) := spine cap d L
theorem cap_size (b : Bool) : (cap b).size = 12 := by sorry
theorem back_size (d : ℕ → Bool) (L : ℕ) (hL : 0 < L) : (back d L).size = 12 * L := by sorry
theorem back_spec (d : ℕ → Bool) (L : ℕ) : (back d L).spec = (back (fun _ => false) L).spec := by sorry
theorem back_law (q : ℤ) (d : ℕ → Bool) (L : ℕ) : law q (back d L) = law q (back (fun _ => false) L) := by sorry
theorem back_rooted (d e : ℕ → Bool) (L : ℕ) (h : RootIso (back d L) (back e L)) : ∀ i < L, d i = e i := by sorry
end Nullity.Tree
-- Nullity.Bits
namespace Nullity.Weights
def bits (m : ℕ) (b : Fin m → Bool) (i : ℕ) : Bool :=
  decide (i ∈ Finset.univ.image (fun j : Fin m => 2 * j.val + (b j).toNat))
theorem bits_pair (m : ℕ) (b : Fin m → Bool) (j : Fin m) (k : Bool) : bits m b (2 * j.val + k.toNat) = true ↔ k = b j := by sorry
theorem bits_after (m : ℕ) (b : Fin m → Bool) (i : ℕ) (hi : 2 * m ≤ i) : bits m b i = false := by sorry
theorem bits_sum (s t : ℤ) (m : ℕ) (b : Fin m → Bool) :
    ∑ j ∈ Finset.range (4 * m + 1), ((bits m b j).toNat : ℤ) * W s t (4 * m + 1) j =
      encode s t m b := by sorry
end Nullity.Weights
-- Nullity.Tail
namespace Nullity.Tree
open Polynomial Nullity.Weights
def front (G : Bool → Tree) (x : ℕ → Bool) (H : Tree) : ℕ → Tree
  | 0 => H
  | n + 1 => link (G (x 0)) (front G (fun i => x (i+1)) H n)
theorem front_coeff (G : Bool → Tree) (q s c t δ : ℤ)
    (h₀ : ∀ b, ((law q (G b)).1).coeff 0 = s)
    (ha₀ : ∀ b, ((law q (G b)).2).coeff 0 = c)
    (h₁ : ((law q (G true)).1).coeff 1 - ((law q (G false)).1).coeff 1 = δ)
    (ha₁ : ((law q (G true)).2).coeff 1 = ((law q (G false)).2).coeff 1)
    (ht : t = q * c ^ 2) (H : Tree) (m : ℕ) (b : Fin m → Bool) :
    (law q (front G (bits m b) H (4*m+1))).1.coeff 1 -
      (law q (front G (fun _ => false) H (4*m+1))).1.coeff 1 =
      δ * ((law q H).1.coeff 0 * encode s t m b +
        q*c*(law q H).2.coeff 0 * ∑ j : Fin m, W s t (4*m) (2*j.val+(b j).toNat)) := by sorry
end Nullity.Tree
-- Nullity.Readout
namespace Nullity.Tree
theorem front_back_size (x d : ℕ → Bool) (L : ℕ) (hL : 0 < L) (n : ℕ) : (front shrub x (back d L) n).size = 10 * n + 12 * L := by sorry
theorem front_back_rooted (x d e : ℕ → Bool) (L : ℕ) (hL : 0 < L) (n : ℕ)
    (h : RootIso (front shrub x (back d L) n) (front shrub x (back e L) n)) :
    ∀ i < L, d i = e i := by sorry
end Nullity.Tree
-- Nullity.Weights
namespace Nullity.Weights
variable {s t : ℤ}
theorem F_pos (hs : 0 < s) (ht : 0 < t) (n : ℕ) : 0 < F s t n := by sorry
theorem grow_four (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2) (n : ℕ) : 2 * t^2 * F s t n ≤ F s t (n + 4) := by sorry
theorem W_sub (s t : ℤ) (L k : ℕ) (h : 2*k + 3 ≤ L) : W s t L k - W s t L (k+1) = (-t)^k * t * F s t (L - 2*k - 3) := by sorry
def gap (s t : ℤ) (L j : ℕ) : ℤ := t^(2*j+1) * F s t (L-4*j-3)
theorem W_gap (s t : ℤ) (L j : ℕ) (h : 4*j+3 ≤ L) : W s t L (2*j) - W s t L (2*j+1) = gap s t L j := by sorry
theorem gap_pos (hs : 0 < s) (ht : 0 < t) (L j : ℕ) : 0 < gap s t L j := by sorry
theorem gap_double (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2) (L j : ℕ) (hl : 4*j+7 ≤ L) : 2 * gap s t L (j+1) ≤ gap s t L j := by sorry
def part (s t : ℤ) (L j n : ℕ) (b : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, W s t L (2 * (j + i.val) + (b i).toNat)
theorem split_part (s t : ℤ) (L j n : ℕ) (b : Fin (n+1) → Bool) :
    part s t L j (n+1) b =
      W s t L (2*j + (b 0).toNat) + part s t L (j+1) n (fun i => b i.succ) := by sorry
theorem tail_lt (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2)
    (L j n : ℕ) (hl : 4*(j+1+n) ≤ L) (b c : Fin n → Bool) :
    part s t L (j+1) n b - part s t L (j+1) n c < gap s t L j := by sorry
theorem encode_injective (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2) (m : ℕ) : Function.Injective (encode s t m) := by sorry
end Nullity.Weights
-- Nullity.TwoWeights
namespace Nullity.Weights
def encode2 (s t X Y : ℤ) (m : ℕ) (b : Fin m → Bool) : ℤ :=
  X * encode s t m b + Y * ∑ j : Fin m, W s t (4*m) (2*j.val + (b j).toNat)
variable {s t X Y : ℤ}
theorem encode2_injective (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2)
    (hX : 0 < X) (hY : 0 < Y) (m : ℕ) :
    Function.Injective (encode2 s t X Y m) := by sorry
end Nullity.Weights
-- Nullity.Spectrum
namespace Nullity.Tree
open Matrix Polynomial
section Bridge
variable {R : Type*} [CommRing R] {m n : Type*} [DecidableEq m] [DecidableEq n]
variable [Fintype m] [Fintype n]
end Bridge
def adjacency (a : Tree) : Matrix a.V a.V ℤ := by
  classical
  exact Matrix.of fun i j => if a.edge i j then 1 else 0
theorem adjacency_charpoly (a : Tree) : a.adjacency.charpoly = a.spec.1 := by sorry
theorem delete_root_charpoly (a : Tree) : (a.adjacency.submatrix (Subtype.val : {x // x ≠ a.root} → a.V) Subtype.val).charpoly = a.spec.2 := by sorry
theorem card_V (a : Tree) : Fintype.card a.V = a.size := by sorry
theorem edge_symm (a : Tree) : ∀ x y, a.edge x y → a.edge y x := by
  induction a with
  | tip => simp [edge]
  | link a b ha hb =>
    intro x y
    change a.V ⊕ b.V at x y
    cases x <;> cases y <;> simp [edge]
    · exact ha _ _
    · exact hb _ _
theorem edge_irrefl (a : Tree) : ∀ x, ¬a.edge x x := by
  induction a with
  | tip => simp [edge]
  | link a b ha hb =>
    intro x
    change a.V ⊕ b.V at x
    cases x <;> simp [edge, ha, hb]
def graph (a : Tree) : SimpleGraph a.V where
  Adj := a.edge
  symm := ⟨edge_symm a⟩
  loopless := ⟨edge_irrefl a⟩
theorem graph_adjacency (a : Tree) [DecidableRel a.graph.Adj] : a.graph.adjMatrix ℤ = a.adjacency := by sorry
theorem graph_isTree (a : Tree) : a.graph.IsTree := by sorry
end Nullity.Tree
-- Nullity.Chain
namespace Nullity.Tree
open Polynomial
def chain (b : Bool) : ℕ → Tree
  | 0 => shrub b
  | k + 1 => link (shrub b) (chain b k)
theorem chain_size (b : Bool) (k : ℕ) : (chain b k).size = 10*(k+1) := by sorry
theorem chain_spec (k : ℕ) : (chain true k).spec = (chain false k).spec := by sorry
def activity (q : ℤ) (a : Tree) : ℝ :=
  (((law q a).2.eval 1 : ℤ) : ℝ) / (q : ℝ)^a.size
theorem activity_bounds (q : ℤ) (hq : 2 ≤ q) (a : Tree) : 0 ≤ activity q a ∧ activity q a ≤ 1/2 := by sorry
theorem activity_link (q : ℤ) (hq : 2 ≤ q) (a b : Tree) : activity q (link a b) = activity q a * (1 - activity q b) := by sorry
theorem scale_activity (q : ℤ) (a : Tree) : correction q a = ((q : ℝ)+1) * activity q a := by sorry
theorem shrub_corr (q : ℤ) : correction q (shrub true) - correction q (shrub false) = gap q := by sorry
theorem chainIdentity (q : ℤ) (hq : 2 ≤ q) (k : ℕ) :
    (1+activity q (shrub true)) *
      ((1+activity q (shrub false)) * (mean q (chain true k) - mean q (chain false k)) -
        activity q (shrub false) * (correction q (chain true k) - correction q (chain false k))) =
        gap q * ((k:ℝ)+1+activity q (chain true k)) := by sorry
theorem chain_gap_four_ninths (q : ℤ) (hq : 2 ≤ q) (k : ℕ) : 4 * ((k:ℝ)+1) * gap q / 9 ≤ mean q (chain true k) - mean q (chain false k) := by sorry
end Nullity.Tree
-- Nullity.Degree
namespace Nullity.Tree
open scoped Classical
def fits : Tree → ℕ → Bool
  | tip, d => decide (d ≤ 3)
  | link a b, d => fits a (d+1) && fits b 1
theorem degree_of_fits (a : Tree) (d : ℕ) (h : fits a d = true) (v : a.V) : a.graph.degree v ≤ 3 := by sorry
theorem chain_degree (b : Bool) (k : ℕ) : ∀ v : (chain b k).V, (chain b k).graph.degree v ≤ 3 := by sorry
end Nullity.Tree
-- Nullity.DegreePath
namespace Nullity.Tree
open scoped Classical
theorem front_back_degree (x d : ℕ → Bool) (L n : ℕ) (v : (front shrub x (back d L) n).V) : (front shrub x (back d L) n).graph.degree v ≤ 3 := by sorry
end Nullity.Tree
-- Nullity.State
namespace Nullity.Tree
open Polynomial
variable {K : Type} [Field K] [DecidableEq K]
def combine : Option K × ℕ → Option K × ℕ → Option K × ℕ
  | (none, i), (none, j) => (none, i + j)
  | (none, i), (some e, j) => (none, i + j + if e = 0 then 1 else 0)
  | (some d, i), (none, j) => (some d, i + j)
  | (some d, i), (some e, j) =>
    (if e = 0 then none else some (d - e⁻¹), i + j)
def state : (a : Tree) → (a.V → K) → Option K × ℕ
  | tip, d => (some (d ()), 0)
  | link a b, d =>
    combine (state a (fun i => d (Sum.inl i))) (state b (fun i => d (Sum.inr i)))
def exponent (s : Option K × ℕ) : ℕ := s.2 + if s.1 = some 0 then 1 else 0
variable (K) [Fintype K]
def sumLaw (a : Tree) : ℤ[X] :=
  ∑ d : a.V → K, X ^ exponent (state a d)
def sumActive (a : Tree) : ℤ[X] :=
  ∑ d : a.V → K, if (state a d).1 = some 0 then X ^ (state a d).2 else 0
end Nullity.Tree
-- Nullity.Kernel
namespace Nullity.Tree
open scoped Classical
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
def weight : Option K × ℕ → K → K → ℕ
  | (none, i), x, _ => if x = 0 then Fintype.card K ^ i else 0
  | (some d, i), x, u => if u = d * x then Fintype.card K ^ i else 0
theorem weight_combine (s t : Option K × ℕ) (x u : K) : weight (combine s t) x u = ∑ y : K, weight s x (u - y) * weight t y (-x) := by sorry
theorem weight_sum (s : Option K × ℕ) : ∑ x : K, weight s x 0 = Fintype.card K ^ exponent s := by sorry
omit [DecidableEq K] [Fintype K] in
section
def perturb (a : Tree) (d : a.V → K) : Matrix a.V a.V K :=
  Matrix.of (fun i j => if a.edge i j then (1 : K) else 0) + Matrix.diagonal d
end
theorem exponent_eq_finrank (a : Tree) (d : a.V → K) : exponent (state a d) = Module.finrank K (LinearMap.ker (Matrix.toLin' (perturb a d))) := by sorry
open Polynomial
theorem sumLaw_eq_kernel (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) :
    sumLaw K a =
      ∑ d : a.V → K, (X : ℤ[X]) ^ Module.finrank K
        (LinearMap.ker (Matrix.toLin' (perturb a d))) := by sorry
end Nullity.Tree
-- Nullity.Aggregate
namespace Nullity.Tree
open Polynomial
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
theorem law_eq_sums (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) : law (Fintype.card K) a = (sumLaw K a, sumActive K a) := by sorry
end Nullity.Tree
-- Nullity.Signal
namespace Nullity.Tree
open Polynomial Nullity.Weights
def signal (m : ℕ) (b : Fin m → Bool) : Tree :=
  spine (fun x => cell x false) (bits m b) (4*m+1)
theorem signal_size (m : ℕ) (b : Fin m → Bool) : (signal m b).size = 21 * (4*m+1) := by sorry
theorem signal_spec (m : ℕ) (b : Fin m → Bool) : (signal m b).spec = (signal m (fun _ => false)).spec := by sorry
theorem law_zero_bounds (q : ℤ) (hq : 2 ≤ q) (a : Tree) :
    0 < (law q a).1.coeff 0 ∧ 0 < (law q a).2.coeff 0 ∧
    (q - 1) * (law q a).2.coeff 0 ≤ (law q a).1.coeff 0 := by sorry
theorem deletion_bound (q s c : ℤ) (hq : 2 ≤ q) (hc : 0 < c) (hs : (q-1)*c ≤ s) : q*c^2 ≤ 2*s^2 := by sorry
theorem signal_injective (q : ℤ) (hq : 2 ≤ q) (m : ℕ) : Function.Injective (fun b => ((law q (signal m b)).1).coeff 1) := by sorry
end Nullity.Tree
-- Nullity.Dominance
namespace Nullity.Tree
open Polynomial
def distribution (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) : ℤ[X] :=
  ∑ d : a.V → K, X ^ Module.finrank K (LinearMap.ker (Matrix.toLin' (perturb a d)))
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem distribution_eq (a : Tree) : distribution K a = (law (Fintype.card K) a).1 := by sorry
omit [DecidableEq K] in
theorem field_size : 2 ≤ (Fintype.card K : ℤ) := by sorry
theorem active_nonneg (a : Tree) (n : ℕ) : 0 ≤ (law (Fintype.card K) a).2.coeff n := by sorry
def flow (q : ℤ) (a : Tree) : ℤ[X] :=
  X * (C (factor q) * (C q * (law q a).2 + X * (law q a).2))
theorem attachment (q : ℤ) (a : Tree) : (law q (link a (sch true))).1 - (law q (link a (sch false))).1 = (X - 1) * flow q a := by sorry
theorem flow_sign (a : Tree) : (∀ n, 0 ≤ (flow (Fintype.card K) a).coeff n) ∧ 0 < (flow (Fintype.card K) a).coeff 1 := by sorry
def cumulative (p : ℤ[X]) (n : ℕ) := ∑ i ∈ Finset.range (n+1), p.coeff i
theorem cumulative_count (a : Tree) (n : ℕ) :
    cumulative (distribution K a) n =
    ↑(Finset.univ.filter (fun d : a.V → K =>
      Module.finrank K (LinearMap.ker (Matrix.toLin' (perturb a d))) ≤ n)).card := by sorry
theorem stochastic_switch (a : Tree) :
    let l := link a (sch false)
    let r := link a (sch true)
    l.adjacency.charpoly = r.adjacency.charpoly ∧
    l.size = r.size ∧
    (∀ n, cumulative (distribution K r) n ≤ cumulative (distribution K l) n) ∧
    cumulative (distribution K r) 1 < cumulative (distribution K l) 1 := by sorry
end Nullity.Tree
-- Nullity.Multiplicity
namespace Nullity.Tree
def Iso (a b : Tree) : Prop :=
  ∃ e : a.V ≃ b.V, ∀ i j, a.edge i j ↔ b.edge (e i) (e j)
theorem Iso.refl (a : Tree) : Iso a a := by sorry
theorem Iso.symm {a b : Tree} (h : Iso a b) : Iso b a := by sorry
theorem Iso.trans {a b c : Tree} (h : Iso a b) (g : Iso b c) : Iso a c := by sorry
theorem many_unrooted {ι : Type} [Fintype ι] (T : ι → Tree) (n : ℕ)
    (hsize : ∀ i, (T i).size = n)
    (hroot : ∀ i j, RootIso (T i) (T j) → i = j) :
    ∃ s : Finset ι, Fintype.card ι ≤ n * s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (T i) (T j) → i = j := by sorry
end Nullity.Tree
-- Nullity.Family
namespace Nullity.Tree
open Polynomial Nullity.Weights
def family (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) : Tree :=
  mixed (bits m b) (fun j => if h : j < 4*m+1 then d ⟨j, h⟩ else false) (4*m+1)
theorem family_size (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) : Fintype.card (family m b d).V = 21*(4*m+1) := by sorry
theorem family_cospectral (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    (family m b d).adjacency.charpoly = (signal m (fun _ => false)).adjacency.charpoly := by sorry
theorem family_multiplicity (m : ℕ) (b : Fin m → Bool) :
    ∃ s : Finset (Fin (4*m+1) → Bool), 2^(4*m+1) ≤ 21*(4*m+1)*s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (family m b i) (family m b j) → i = j := by sorry
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem family_law (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) : distribution K (family m b d) = distribution K (signal m b) := by sorry
theorem family_separation (m : ℕ) (b b' : Fin m → Bool) (d d' : Fin (4*m+1) → Bool) :
    (distribution K (family m b d)).coeff 1 = (distribution K (family m b' d')).coeff 1
      ↔ b = b' := by sorry
theorem family_distribution_iff (m : ℕ) (b b' : Fin m → Bool) (d d' : Fin (4*m+1) → Bool) :
    distribution K (family m b d) = distribution K (family m b' d') ↔ b = b' := by sorry
theorem family_count (m : ℕ) : Fintype.card (Fin m → Bool) = 2^m := by sorry
end Nullity.Tree
-- Nullity.Exponential
namespace Nullity.Tree
open Polynomial
theorem family_exponential (m : ℕ) (hm : 3 ≤ m) (b : Fin m → Bool) :
    ∃ s : Finset (Fin (4 * m + 1) → Bool), 2 ^ m ≤ s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (family m b i) (family m b j) → i = j := by sorry
theorem shrub_examples :
    (law 2 (link tip (sch false))).1 = 467 + 449 * X + 108 * X^2 ∧
    (law 2 (link tip (sch true))).1 = 467 + 425 * X + 120 * X^2 + 12 * X^3 ∧
    (law 3 (link tip (sch false))).1 = 37168 + 19508 * X + 2373 * X^2 ∧
    (law 3 (link tip (sch true))).1 = 37168 + 19130 * X + 2625 * X^2 + 126 * X^3 := by sorry
end Nullity.Tree
-- Nullity.Split
namespace Nullity.Tree
open Polynomial Nullity.Weights
open scoped Classical
theorem shrub_change (q : ℤ) :
    (law q (shrub true)).1 - (law q (shrub false)).1 =
      (X - 1) * C (factor q) * X * (C q + X) ∧
    (law q (shrub true)).2 - (law q (shrub false)).2 = C (factor q) * X^2 := by sorry
theorem front_separates (q : ℤ) (hq : 2 ≤ q) (H : Tree) (m : ℕ) :
    Function.Injective (fun b => (law q (front shrub (bits m b) H (4*m+1))).1.coeff 1) := by sorry
def pad {L : ℕ} (d : Fin L → Bool) (i : ℕ) := if h : i < L then d ⟨i,h⟩ else false
def splitTree (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) : Tree :=
  front shrub (bits m b) (back (pad d) (4*m+1)) (4*m+1)
theorem split_size (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) : (splitTree m b d).size = 22*(4*m+1) := by sorry
theorem split_degree (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) (v : (splitTree m b d).V) : (splitTree m b d).graph.degree v ≤ 3 := by sorry
theorem spec_const (x d : ℕ → Bool) (L n : ℕ) :
    (front shrub x (back d L) n).spec =
      (front shrub (fun _ => false) (back (fun _ => false) L) n).spec := by sorry
theorem split_cospectral (m : ℕ) (b b' : Fin m → Bool) (d d' : Fin (4*m+1) → Bool) :
    (splitTree m b d).adjacency.charpoly = (splitTree m b' d').adjacency.charpoly := by sorry
theorem law_const (q : ℤ) (x d : ℕ → Bool) (L n : ℕ) :
    law q (front shrub x (back d L) n) =
      law q (front shrub x (back (fun _ => false) L) n) := by sorry
theorem split_counts (K : Type) [Field K] [DecidableEq K] [Fintype K]
    (m : ℕ) (b b' : Fin m → Bool) (d d' : Fin (4*m+1) → Bool) :
    let p := distribution K (splitTree m b d)
    let r := distribution K (splitTree m b' d')
    (p.coeff 1 = r.coeff 1 ↔ b = b') ∧ (p = r ↔ b = b') := by sorry
theorem split_multiplicity (m : ℕ) (b : Fin m → Bool) :
    ∃ s : Finset (Fin (4*m+1) → Bool), 2^(4*m+1) ≤ 22*(4*m+1)*s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (splitTree m b i) (splitTree m b j) → i = j := by sorry
theorem split_exponential (m : ℕ) (hm : 3 ≤ m) (b : Fin m → Bool) :
    ∃ s : Finset (Fin (4*m+1) → Bool), 2^m ≤ s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (splitTree m b i) (splitTree m b j) → i = j := by sorry
end Nullity.Tree
-- Nullity.Identities
namespace Nullity.Tree
open Polynomial
def pathChi : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => (path n).spec.1
theorem pathChi_one : pathChi 1 = X := by sorry
theorem pathChi_step (n : ℕ) : pathChi (n + 2) = X * pathChi (n + 1) - pathChi n := by sorry
theorem sch_delete (b : Bool) : (sch b).spec.2 = X^8 - 6*X^6 + 10*X^4 - 4*X^2 := by sorry
variable (q : ℤ)
def branchLaw (H : Tree) : ℤ[X] := (law q H).1 - X * (law q H).2
theorem branchLaw_link (H G : Tree) :
    branchLaw q (link H G) =
      branchLaw q H * (law q G).1 +
      (C q - C (q - 1) * X) * (law q H).2 * (law q G).2 := by sorry
def pathP : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => (law q (path n)).1
theorem pathP_one : pathP q 1 = C (q - 1) + X := by sorry
theorem pathP_step (n : ℕ) : pathP q (n + 2) = C (q - 1) * pathP q (n + 1) + C q * pathP q n := by sorry
theorem pathU_one : (law q (path 0)).2 = 1 := by sorry
theorem pathU_step (n : ℕ) : (law q (path (n + 1))).2 = branchLaw q (path n) := by sorry
theorem pathC_step (n : ℕ) : branchLaw q (path (n + 1)) = C (q - 1) * pathP q (n + 1) + (C q - C (q - 1) * X) * (law q (path n)).2 := by sorry
def deleteLaw (H : Tree) : ℤ[X] :=
  (H.children.map (fun G => (law q G).1)).prod
theorem deleteLaw_eq (H : Tree) : C q * deleteLaw q H = X * (law q H).1 + (1 - X) * (C q + X) * (law q H).2 := by sorry
theorem active_eq_of_delete {H G : Tree} (hp : (law q H).1 = (law q G).1) (hd : deleteLaw q H = deleteLaw q G) : (law q H).2 = (law q G).2 := by sorry
theorem twin_deleteLaw (b : Bool) : deleteLaw q (twin b) = pathP q 3 * (law q (link (link (link tip tip) tip) (path 3))).1 := by sorry
theorem sch_E_two : (law q (link (path 1) (path 1))).1 = (pathP q 2)^2 + (1 - X) * (C q + X) * (C (q - 1))^2 := by sorry
theorem sch_products :
    (law q (sch false)).2 = C (q - 1) *
      (branchLaw q (path 1) * pathP q 5 +
        (C q - C (q - 1) * X) * C (q - 1) * (law q (path 4)).2) ∧
    (law q (sch true)).2 = branchLaw q (path 2) *
      (C (q - 1) * (law q (link (path 1) (path 1))).1 +
        (C q - C (q - 1) * X) * C (q - 1) * branchLaw q (path 1)) := by sorry
end Nullity.Tree
-- Nullity.Induced
namespace Nullity.Tree
open scoped Classical
def induced (a : Tree) (d : a.V → Bool) :
    Matrix {i // d i = true} {i // d i = true} (ZMod 2) :=
  Matrix.of fun i j => if a.edge i.val j.val then 1 else 0
namespace Induced
structure Stat where
  active : Bool
  lost : ℕ
  pairs : ℕ
  hidden : ℕ
def Stat.join (s t : Stat) : Stat where
  active := s.active && !t.active
  lost := s.lost + t.lost
  pairs := s.pairs + t.pairs + if s.active && t.active then 1 else 0
  hidden := s.hidden + t.hidden + if !s.active && t.active then 1 else 0
def stat : (a : Tree) → (a.V → Bool) → Stat
  | tip, d => ⟨d (), if d () then 0 else 1, 0, 0⟩
  | link a b, d =>
    (stat a (fun i => d (.inl i))).join (stat b (fun i => d (.inr i)))
def Stat.boundary (s : Stat) : Option (ZMod 2) × ℕ :=
  (if s.active then some 0 else none, s.hidden)
def Stat.nullity (s : Stat) : ℕ := s.hidden + if s.active then 1 else 0
theorem Stat.boundary_join (s t : Stat) : (s.join t).boundary = combine s.boundary t.boundary := by sorry
theorem Stat.exponent_boundary (s : Stat) : exponent s.boundary = s.nullity := by sorry
theorem Stat.join_size (s t : Stat) : 2 * (s.join t).pairs + (s.join t).nullity = (2 * s.pairs + s.nullity) + (2 * t.pairs + t.nullity) := by sorry
theorem stat_sizes (a : Tree) (d : a.V → Bool) :
    Fintype.card {i // d i = true} = 2 * (stat a d).pairs + (stat a d).nullity ∧
    a.size = Fintype.card {i // d i = true} + (stat a d).lost := by sorry
theorem stat_nullity (a : Tree) (d : a.V → Bool) : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (induced a d))) = (stat a d).nullity := by sorry
theorem stat_rank (a : Tree) (d : a.V → Bool) : (induced a d).rank = 2 * (stat a d).pairs := by sorry
end Induced
end Nullity.Tree
-- Nullity.Interlace
namespace Nullity.Tree
open Polynomial Induced
namespace Induced
end Induced
theorem law_interlace (q : ℤ) (a : Tree) :
    (law q a).1 = ∑ d : a.V → Bool,
      C (q - 1) ^ (a.size - Fintype.card {i // d i = true}) *
      (C q - C (q - 1) * X) ^ ((induced a d).rank / 2) *
      X ^ Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (induced a d))) := by sorry
theorem kernel_interlace (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) :
    (∑ d : a.V → K, (X : ℤ[X]) ^ Module.finrank K
      (LinearMap.ker (Matrix.toLin' (perturb a d)))) =
    ∑ d : a.V → Bool,
      C ((Fintype.card K : ℤ) - 1) ^ (a.size - Fintype.card {i // d i = true}) *
      (C (Fintype.card K : ℤ) - C ((Fintype.card K : ℤ) - 1) * X) ^ ((induced a d).rank / 2) *
      X ^ Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (induced a d))) := by sorry
end Nullity.Tree
-- Nullity.Concentration
namespace Nullity.Concentration
open scoped BigOperators Classical
open Finset Real
variable {ι κ K : Type}
def UnitDiff (f : (ι → K) → ℝ) : Prop :=
  ∀ (i : ι) (x y : ι → K), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1
variable [Fintype K] [Nonempty K]
theorem mgf [Fintype ι] [DecidableEq ι] {f : (ι → K) → ℝ} (hf : UnitDiff f) (z : ℝ) :
    (𝔼 x, exp ((f x - 𝔼 y, f y) * z)) ≤ exp (Fintype.card ι * (z^2/2)) := by sorry
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {f : (ι → K) → ℝ} {t : ℝ}
theorem upper (hf : UnitDiff f) (ht : 0 < t) :
    (↑(univ.filter (fun x => (𝔼 y, f y) + t ≤ f x)).card : ℝ) / Fintype.card (ι → K) ≤
      exp (-(t^2) / (2 * Fintype.card ι)) := by sorry
theorem lower (hf : UnitDiff f) (ht : 0 < t) :
    (↑(univ.filter (fun x => f x ≤ (𝔼 y, f y) - t)).card : ℝ) / Fintype.card (ι → K) ≤
      exp (-(t^2) / (2 * Fintype.card ι)) := by sorry
end Nullity.Concentration
-- Nullity.Lipschitz
namespace Nullity.Tree
def dim (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) (d : a.V → K) : ℝ :=
  (Module.finrank K (LinearMap.ker (Matrix.toLin' (perturb a d))) : ℝ)
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem dim_lipschitz (a : Tree) (i : a.V) (f g : a.V → K) (h : ∀ j, j ≠ i → f j = g j) : |dim K a f - dim K a g| ≤ 1 := by sorry
end Nullity.Tree
-- Nullity.Expectation
namespace Nullity.Tree
open Polynomial
open scoped BigOperators
theorem expect_dim (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) : (@Finset.expect (a.V → K) ℝ Real.instAddCommMonoid
    (@Algebra.toModule NNRat ℝ instCommSemiringNNRat Real.semiring
      (@DivisionSemiring.toNNRatAlgebra ℝ
        (@Semifield.toDivisionSemiring ℝ (@Field.toSemifield ℝ Real.instField))
        (@IsStrictOrderedRing.toCharZero ℝ Real.semiring Real.partialOrder
          Real.instIsStrictOrderedRing))) Finset.univ (fun d => dim K a d)) = mean (Fintype.card K) a := by sorry
end Nullity.Tree
-- Nullity.Separation
namespace Nullity.Tree
open scoped BigOperators Classical
open Finset Nullity.Concentration
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
def tailProb (a : Tree) (x : ℝ) : ℝ :=
  ((univ.filter (fun d => x ≤ dim K a d)).card : ℝ) / Fintype.card (a.V → K)
theorem tail_separation (l r : Tree) (N g : ℝ)
    (hl : (Fintype.card l.V : ℝ) = N) (hr : (Fintype.card r.V : ℝ) = N)
    (h : 0 < g) (hh : g ≤ mean (Fintype.card K) r - mean (Fintype.card K) l) :
    let x := mean (Fintype.card K) l + g / 2
    1 - 2 * Real.exp (-(g^2) / (8*N)) ≤ tailProb K r x - tailProb K l x := by sorry
end Nullity.Tree
-- Nullity.Variation
namespace Nullity.Tree
open scoped Classical
open Finset
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
def prob (a : Tree) (s : Set ℝ) : ℝ :=
  ((univ.filter (fun d => dim K a d ∈ s)).card : ℝ) / Fintype.card (a.V → K)
def tv (a b : Tree) := ⨆ s : Set ℝ, |prob K a s - prob K b s|
theorem prob_bounds (a : Tree) (s : Set ℝ) : 0 ≤ prob K a s ∧ prob K a s ≤ 1 := by sorry
theorem tv_bounds (a b : Tree) : tv K a b ≤ 1 ∧ ∀ x, tailProb K a x - tailProb K b x ≤ tv K a b := by sorry
end Nullity.Tree
-- Nullity.Subcubic
namespace Nullity.Tree
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem chain_tv (k : ℕ) :
    (chain true k).adjacency.charpoly = (chain false k).adjacency.charpoly ∧
    1 - 2 * Real.exp (-(((k:ℝ)+1) * gap (Fintype.card K)^2) / 405) ≤
      tv K (chain true k) (chain false k) := by sorry
end Nullity.Tree
-- Nullity.Fringe
namespace Nullity.Tree
open Polynomial
def copies (b : Bool) : Tree → ℕ
  | tip => 0
  | link a c => copies b a + copies b c + if c = shrub b then 1 else 0
inductive Rise : Tree → Tree → Prop
  | here (a) : Rise (link a (shrub false)) (link a (shrub true))
  | left {a a'} (c) : Rise a a' → Rise (link a c) (link a' c)
  | right (a) {c c'} : Rise c c' → Rise (link a c) (link a c')
theorem rise_shape {a b : Tree} (h : Rise a b) : a.size = b.size ∧ 10 < a.size ∧ a.spec = b.spec := by sorry
def oriented (b : Bool) (s t : Tree) : Prop := if b then Rise t s else Rise s t
theorem walks (b : Bool) (k : ℕ) (s : Tree) (hn : k ≤ copies b s) : ∃ f : ℕ → Tree, f 0 = s ∧ ∀ i < k, oriented b (f i) (f (i+1)) := by sorry
theorem rise_mean_formula {s t : Tree} (h : Rise s t) (q : ℤ) (hq : 2 ≤ q) : ∃ a, mean q t - mean q s = gap q * (1 - activity q a) := by sorry
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem rise_order {s t : Tree} (h : Rise s t) :
    (∀ j, cumulative (distribution K t) j ≤ cumulative (distribution K s) j) ∧
    (distribution K t).coeff 1 < (distribution K s).coeff 1 ∧
    gap (Fintype.card K) / 2 ≤ mean (Fintype.card K) t - mean (Fintype.card K) s := by sorry
end Nullity.Tree
-- Nullity.Band
namespace Nullity.Tree
def band (s : Tree) (k : ℕ) : Prop :=
  ∃ f : ℕ → Tree, f k = s ∧ ∀ i < 2*k, Rise (f i) (f (i+1))
theorem band_of_copies (s : Tree) (k : ℕ) (hn : ∀ b, k ≤ copies b s) : band s k := by sorry
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem rising_pair (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) :
    (f i).size = (f j).size ∧
    (f i).adjacency.charpoly = (f j).adjacency.charpoly ∧
    (∀ r, cumulative (distribution K (f j)) r ≤ cumulative (distribution K (f i)) r) ∧
    (distribution K (f j)).coeff 1 < (distribution K (f i)).coeff 1 ∧
    (↑(j-i) : ℝ) * gap (Fintype.card K) / 2 ≤
      mean (Fintype.card K) (f j) - mean (Fintype.card K) (f i) := by sorry
theorem rising_tv (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) :
    1 - 2 * Real.exp (-((↑(j-i) : ℝ) * gap (Fintype.card K) / 2)^2 /
      (8 * (f i).size)) ≤ tv K (f j) (f i) := by sorry
end Nullity.Tree
-- Nullity.Plane
namespace Nullity.Tree
open Finset
def pack : Tree → BinaryTree Unit
  | tip => .nil
  | link a b => .node () (pack a) (pack b)
def unpack : BinaryTree Unit → Tree
  | .nil => tip
  | .node _ a b => link (unpack a) (unpack b)
theorem pack_unpack (a : BinaryTree Unit) : pack (unpack a) = a := by
  induction a <;> simp [pack, unpack, *]
def plane (n : ℕ) : Finset Tree :=
  (BinaryTree.treesOfNumNodesEq n).map ⟨unpack, Function.LeftInverse.injective pack_unpack⟩
theorem mem_plane (n : ℕ) (s : Tree) : s ∈ plane n ↔ s.size = n+1 := by sorry
theorem card_plane (n : ℕ) : (plane n).card = catalan n := by sorry
def graft : Tree × Tree ↪ Tree :=
  ⟨fun p => link p.1 p.2, by rintro ⟨_,_⟩ ⟨_,_⟩ e; simpa using e⟩
def pool : ℕ → Finset Tree
  | 0 => ∅
  | n+1 => insert tip (((pool n) ×ˢ (pool n)).map graft)
theorem in_pool (s : Tree) (n : ℕ) (h : s.size ≤ n) : s ∈ pool n := by sorry
def radius : ℝ := 1/4 + 1/8388608
def mass (b : Bool) (s : Tree) : ℝ := radius ^ s.size * (1/2:ℝ) ^ copies b s
theorem mass_pos (b : Bool) (s : Tree) : 0 < mass b s := by sorry
def total (b : Bool) (n : ℕ) := ∑ s ∈ pool n, mass b s
theorem total_step (b : Bool) (n : ℕ) : total b (n+1) = radius + total b n * (total b n - if shrub b ∈ pool n then radius^10/2 else 0) := by sorry
theorem total_bound (b : Bool) (n : ℕ) : total b n ≤ 1/2 := by sorry
end Nullity.Tree
-- Nullity.Typical
namespace Nullity.Tree
open Finset Filter
open scoped Classical
def scarce (b : Bool) (n k : ℕ) := (plane n).filter fun s => copies b s < k
theorem scarce_bound (b : Bool) (n k : ℕ) : (scarce b n k).card * radius^(n+1) ≤ (2:ℝ)^k / 2 := by sorry
def missed (n k : ℕ) := (plane n).filter fun s => ¬band s k
theorem missed_bound (n k : ℕ) : ((missed n k).card : ℝ) * radius^(n+1) ≤ 2^k := by sorry
def ratio : ℝ := (1 + 1/4194304) / (4*radius)
theorem typical_bound (n k : ℕ) (h : 4194304*k ≤ n+1) : ((missed n k).card : ℝ) / (plane n).card ≤ 8 * ((n:ℝ)+1)^2 * ratio^(n+1) := by sorry
theorem typical_limit : Tendsto (fun n : ℕ => ((missed n ((n+1)/4194304)).card : ℝ) / (plane n).card) atTop (nhds 0) := by sorry
end Nullity.Tree
-- Nullity.Endpoints
namespace Nullity.Tree
open Nullity.Weights
open scoped Classical
variable (q : ℤ)
def score (u : ℝ) (a : Tree) := mean q a - u * correction q a
def ones (x : ℕ → Bool) (n : ℕ) := ∑ i ∈ Finset.range n, (x i).toNat
theorem ordered_prefix (hq : 2 ≤ q) (H : Tree) (n : ℕ)
    (x y : ℕ → Bool) (hxy : ∀ i < n, x i ≤ y i) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    ((ones y n : ℝ) - ones x n)*gap q/4 ≤
      score q u (front shrub y H n) - score q u (front shrub x H n) := by sorry
theorem ones_bits (m : ℕ) (b : Fin m → Bool) : ones (bits m b) (4*m+1) = m := by sorry
def extreme (m : ℕ) (b : Bool) :=
  front shrub (fun _ => b) (back (fun _ => false) (4*m+1)) (4*m+1)
theorem extreme_size (m : ℕ) (b : Bool) : (extreme m b).size = 22*(4*m+1) := by sorry
theorem extreme_degree (m : ℕ) (b : Bool) (v : (extreme m b).V) : (extreme m b).graph.degree v ≤ 3 := by sorry
theorem extreme_spectrum (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) (c : Bool) :
    (splitTree m b d).adjacency.charpoly = (extreme m c).adjacency.charpoly := by sorry
theorem extreme_means (hq : 2 ≤ q) (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    (m:ℝ)*gap q/4 ≤ mean q (splitTree m b d) - mean q (extreme m false) ∧
    (m:ℝ)*gap q/4 ≤ mean q (extreme m true) - mean q (splitTree m b d) := by sorry
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem extreme_tv (m : ℕ) (hm : 0 < m) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    let g := (m:ℝ) * gap (Fintype.card K) / 4
    let v := 1 - 2 * Real.exp (-(g^2) / (8 * (22*(4*(m:ℝ)+1))))
    v ≤ tv K (splitTree m b d) (extreme m false) ∧
    v ≤ tv K (extreme m true) (splitTree m b d) := by sorry
end Nullity.Tree
-- Nullity.Rates
namespace Nullity.Tree
open Filter
open scoped Classical
theorem typical_middle (n : ℕ) (s : Tree) (hs : s.size = n+1)
    (h : s ∉ missed n ((n+1)/4194304)) :
    let k := (n+1)/4194304
    ∃ f : ℕ → Tree, f k = s ∧ (∀ i ≤ 2*k, (f i).size = n+1) ∧
      ∀ i < 2*k, Rise (f i) (f (i+1)) := by sorry
theorem rate_bound (q : ℤ) (hq : 2 ≤ q) (d N r : ℝ) (hN : 0 < N) (hr : 0 < r)
    (hd : N ≤ r*d) :
    Real.exp (-((gap q/r)^2/8) * N) ≥
      Real.exp (-((d*gap q)^2) / (8*N)) := by sorry
theorem linear_scale (n m : ℕ) (hn : 4194304 ≤ n) (hm : 0 < m) : n ≤ 16777216 * ((n/4194304 : ℕ) : ℝ) / 2 ∧ 22*(4*(m:ℝ)+1) ≤ 440 * (m:ℝ) / 4 := by sorry
theorem exp_rate_limit (q : ℤ) (hq : 2 ≤ q) (r : ℝ) (hr : 0 < r) : Tendsto (fun n : ℕ => Real.exp (-((gap q/r)^2/8) * n)) atTop (nhds 0) := by sorry
end Nullity.Tree
-- Nullity.Unrooted
namespace Nullity.Tree
theorem two_neighbours (q : ℤ) (hq : 2 ≤ q) (A B : Tree) :
    mean q (link (link (shrub true) A) B) - mean q (link (link (shrub false) A) B) =
      gap q * (1 - activity q A) * (1 - activity q B) := by sorry
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem iso_distribution {a b : Tree} (h : Iso a b) : distribution K a = distribution K b := by sorry
theorem rising_strict (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) :
    cumulative (distribution K (f j)) 1 < cumulative (distribution K (f i)) 1 ∧
    ¬Iso (f i) (f j) := by sorry
end Nullity.Tree
-- Nullity.Zero
namespace Nullity.Tree
open Polynomial
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem spectral_zero {a b : Tree} (h : a.adjacency.charpoly = b.adjacency.charpoly) : (distribution K a).coeff 0 = (distribution K b).coeff 0 := by sorry
theorem spectral_zero_probability {a b : Tree}
    (h : a.adjacency.charpoly = b.adjacency.charpoly) :
    ((distribution K a).coeff 0 : ℚ) / Fintype.card (a.V → K) =
    ((distribution K b).coeff 0 : ℚ) / Fintype.card (b.V → K) := by sorry
end Nullity.Tree
-- Nullity.Conclusions
namespace Nullity.Tree
open Finset
open scoped Classical
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
theorem tv_symmetric (a b : Tree) : tv K a b = tv K b a := by sorry
theorem tail_count (a : Tree) (n : ℕ) :
    tailProb K a (↑(n+1 : ℕ)) =
      1 - (cumulative (distribution K a) n : ℝ) / (Fintype.card K : ℝ)^a.size := by sorry
theorem rising_tails (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) :
    (∀ r : ℕ, tailProb K (f i) r ≤ tailProb K (f j) r) ∧
      tailProb K (f i) 2 < tailProb K (f j) 2 := by sorry
theorem tail_ceil (a : Tree) (r : ℝ) : tailProb K a r = tailProb K a (⌈r⌉₊ : ℕ) := by sorry
theorem rising_real_tails (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) (r : ℝ) :
    tailProb K (f i) r ≤ tailProb K (f j) r := by sorry
theorem switch_tails (a : Tree) :
    let l := link a (sch false)
    let u := link a (sch true)
    (∀ r : ℝ, tailProb K l r ≤ tailProb K u r) ∧
    tailProb K l 1 = tailProb K u 1 ∧ tailProb K l 2 < tailProb K u 2 := by sorry
theorem uniform_extremes (m : ℕ) (hm : 0 < m) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    let N := 22 * (4*(m:ℝ)+1)
    let v := 1 - 2 * Real.exp (-((gap (Fintype.card K)/440)^2/8) * N)
    v ≤ tv K (extreme m false) (splitTree m b d) ∧
      v ≤ tv K (splitTree m b d) (extreme m true) := by sorry
theorem uniform_ends (n : ℕ) (hn : 4194304 ≤ n) (f : ℕ → Tree)
    (hsize : ∀ i ≤ 2*(n/4194304), (f i).size = n)
    (hf : ∀ i < 2*(n/4194304), Rise (f i) (f (i+1))) :
    let k := n/4194304
    let v := 1 - 2 * Real.exp (-((gap (Fintype.card K)/16777216)^2/8) * n)
    v ≤ tv K (f 0) (f k) ∧ v ≤ tv K (f k) (f (2*k)) := by sorry
end Nullity.Tree
-- Nullity.Figure
namespace Nullity.Tree
def pathEdge (k i j : ℕ) : Prop :=
  (i+1 = j ∧ j ≤ k) ∨ (j+1 = i ∧ i ≤ k)
def extraEdge (a b i j : ℕ) : Prop :=
  (i = a ∧ j = b) ∨ (j = a ∧ i = b)
def schFigure (u v : Fin 9) : Prop :=
  pathEdge 8 (u.val+1) (v.val+1) ∨ extraEdge 6 9 (u.val+1) (v.val+1)
def twinFigure (u v : Fin 11) : Prop :=
  pathEdge 9 (u.val+1) (v.val+1) ∨ extraEdge 2 10 (u.val+1) (v.val+1) ∨
    extraEdge 5 11 (u.val+1) (v.val+1)
theorem sch_figure (b : Bool) :
    ∃ e : (sch b).V ≃ Fin 9, (e (sch b).root).val + 1 = (if b then 4 else 7) ∧
    ∀ x y, (sch b).edge x y ↔ schFigure (e x) (e y) := by sorry
theorem twin_figure (b : Bool) :
    ∃ e : (twin b).V ≃ Fin 11, (e (twin b).root).val + 1 = (if b then 3 else 6) ∧
    ∀ x y, (twin b).edge x y ↔ twinFigure (e x) (e y) := by sorry
theorem same_unrooted : Iso (sch false) (sch true) ∧ Iso (twin false) (twin true) := by sorry
def deletedIso {n : ℕ} (g : Fin n → Fin n → Prop) (r s : Fin n) :=
  ∃ e : Fin n ≃ Fin n, e r = s ∧
    ∀ x y, x ≠ r → y ≠ r → (g x y ↔ g (e x) (e y))
theorem sch_deletion_distinct : ¬deletedIso schFigure 6 3 := by sorry
theorem twin_deletion_equivalent : deletedIso twinFigure 5 2 := by sorry
end Nullity.Tree
-- Nullity.Main
namespace Nullity.Tree
open Finset
open scoped Classical
theorem subcubic_family (m : ℕ) (hm : 0 < m) :
    let T := splitTree m
    let A := extreme m false
    let B := extreme m true
    (∀ b d, (T b d).size = 88*m+22 ∧ (∀ v, (T b d).graph.degree v ≤ 3) ∧
      (T b d).adjacency.charpoly = A.adjacency.charpoly ∧
      (T b d).adjacency.charpoly = B.adjacency.charpoly) ∧
    (∀ i, (extreme m i).size = 88*m+22 ∧ ∀ v, (extreme m i).graph.degree v ≤ 3) ∧
    (∀ b, ∃ s : Finset (Fin (4*m+1) → Bool),
      2^(4*m+1) ≤ (88*m+22)*s.card ∧ (3 ≤ m → 2^m ≤ s.card) ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (T b i) (T b j) → i = j) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K],
      (∀ d, (univ.image (fun b => (distribution K (T b d)).coeff 1)).card = 2^m) ∧
      (∀ b c d e, ((distribution K (T b d)).coeff 1 = (distribution K (T c e)).coeff 1 ↔ b = c)
        ∧ (distribution K (T b d) = distribution K (T c e) ↔ b = c)) ∧
      ∀ b d, let q : ℤ := Fintype.card K
             let g := (m : ℝ) * gap q / 4
             let v := 1 - 2 * Real.exp (-(g^2) / (8 * (88*(m:ℝ)+22)))
             g ≤ mean q (T b d) - mean q A ∧ g ≤ mean q B - mean q (T b d) ∧
               v ≤ tv K A (T b d) ∧ v ≤ tv K (T b d) B := by sorry
theorem typical_chain (n k : ℕ) (hn : 1 ≤ n) (hk : 4194304*k ≤ n) :
    ∃ bad : Finset Tree, bad ⊆ plane (n-1) ∧
      (bad.card : ℝ) / (plane (n-1)).card ≤ 8 * (n:ℝ)^2 * ratio^n ∧
      ∀ s ∈ plane (n-1), s ∉ bad → ∃ f : ℕ → Tree, f k = s ∧
        (∀ i ≤ 2*k, (f i).size = n) ∧
        ∀ i j, i < j → j ≤ 2*k →
          (f i).adjacency.charpoly = (f j).adjacency.charpoly ∧ ¬Iso (f i) (f j) ∧
          ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K],
            let q : ℤ := Fintype.card K
            let g := ((j-i : ℕ) : ℝ) * gap q / 2
            (∀ r : ℝ, tailProb K (f i) r ≤ tailProb K (f j) r) ∧
            tailProb K (f i) 2 < tailProb K (f j) 2 ∧
            (distribution K (f j)).coeff 1 < (distribution K (f i)).coeff 1 ∧
            g ≤ mean q (f j) - mean q (f i) ∧
            1 - 2 * Real.exp (-(g^2)/(8*n)) ≤ tv K (f i) (f j) := by sorry
end Nullity.Tree
-- Nullity.Representation
namespace Nullity.Tree
open SimpleGraph
open scoped Classical
theorem represent {α : Type} [Fintype α] (G : SimpleGraph α) (h : G.IsTree) (r : α) :
    ∃ a : Tree, ∃ e : a.V ≃ α, e a.root = r ∧
      ∀ x y, a.edge x y ↔ G.Adj (e x) (e y) := by sorry
end Nullity.Tree
