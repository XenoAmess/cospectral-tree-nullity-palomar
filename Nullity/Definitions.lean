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
end Nullity.Tree

-- Nullity.Branches
namespace Nullity.Tree
def RootIso (a b : Tree) : Prop :=
  ∃ e : a.V ≃ b.V, e a.root = b.root ∧
    ∀ i j, a.edge i j ↔ b.edge (e i) (e j)
def children : Tree → Multiset Tree
  | tip => 0
  | link a b => a.children + {b}
end Nullity.Tree

-- Nullity.Multiply
namespace Nullity.Tree
def mixed (x d : ℕ → Bool) : ℕ → Tree
  | 0 => tip
  | 1 => cell (x 0) (d 0)
  | n + 2 => link (cell (x 0) (d 0))
      (mixed (fun i => x (i + 1)) (fun i => d (i + 1)) (n + 1))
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
def correction (q : ℤ) (a : Tree) : ℝ :=
  ((q : ℝ)+1) * (((law q a).2.eval 1 : ℤ) : ℝ) / (q : ℝ)^a.size
end Nullity.Tree

-- Nullity.Back
namespace Nullity.Tree
def cap (b : Bool) := link tip (twin b)
abbrev back (d : ℕ → Bool) (L : ℕ) := spine cap d L
end Nullity.Tree

-- Nullity.Bits
namespace Nullity.Weights
def bits (m : ℕ) (b : Fin m → Bool) (i : ℕ) : Bool :=
  decide (i ∈ Finset.univ.image (fun j : Fin m => 2 * j.val + (b j).toNat))
end Nullity.Weights

-- Nullity.Tail
namespace Nullity.Tree
open Polynomial Nullity.Weights
def front (G : Bool → Tree) (x : ℕ → Bool) (H : Tree) : ℕ → Tree
  | 0 => H
  | n + 1 => link (G (x 0)) (front G (fun i => x (i+1)) H n)
end Nullity.Tree

-- Nullity.Weights
namespace Nullity.Weights
variable {s t : ℤ}
def gap (s t : ℤ) (L j : ℕ) : ℤ := t^(2*j+1) * F s t (L-4*j-3)
def part (s t : ℤ) (L j n : ℕ) (b : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, W s t L (2 * (j + i.val) + (b i).toNat)
end Nullity.Weights

-- Nullity.TwoWeights
namespace Nullity.Weights
def encode2 (s t X Y : ℤ) (m : ℕ) (b : Fin m → Bool) : ℤ :=
  X * encode s t m b + Y * ∑ j : Fin m, W s t (4*m) (2*j.val + (b j).toNat)
variable {s t X Y : ℤ}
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
end Nullity.Tree

-- Nullity.Chain
namespace Nullity.Tree
open Polynomial
def chain (b : Bool) : ℕ → Tree
  | 0 => shrub b
  | k + 1 => link (shrub b) (chain b k)
def activity (q : ℤ) (a : Tree) : ℝ :=
  (((law q a).2.eval 1 : ℤ) : ℝ) / (q : ℝ)^a.size
end Nullity.Tree

-- Nullity.Degree
namespace Nullity.Tree
open scoped Classical
def fits : Tree → ℕ → Bool
  | tip, d => decide (d ≤ 3)
  | link a b, d => fits a (d+1) && fits b 1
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
omit [DecidableEq K] [Fintype K] in
section
def perturb (a : Tree) (d : a.V → K) : Matrix a.V a.V K :=
  Matrix.of (fun i j => if a.edge i j then (1 : K) else 0) + Matrix.diagonal d
end
open Polynomial
end Nullity.Tree

-- Nullity.Signal
namespace Nullity.Tree
open Polynomial Nullity.Weights
def signal (m : ℕ) (b : Fin m → Bool) : Tree :=
  spine (fun x => cell x false) (bits m b) (4*m+1)
end Nullity.Tree

-- Nullity.Dominance
namespace Nullity.Tree
open Polynomial
def distribution (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) : ℤ[X] :=
  ∑ d : a.V → K, X ^ Module.finrank K (LinearMap.ker (Matrix.toLin' (perturb a d)))
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
def flow (q : ℤ) (a : Tree) : ℤ[X] :=
  X * (C (factor q) * (C q * (law q a).2 + X * (law q a).2))
def cumulative (p : ℤ[X]) (n : ℕ) := ∑ i ∈ Finset.range (n+1), p.coeff i
end Nullity.Tree

-- Nullity.Multiplicity
namespace Nullity.Tree
def Iso (a b : Tree) : Prop :=
  ∃ e : a.V ≃ b.V, ∀ i j, a.edge i j ↔ b.edge (e i) (e j)
end Nullity.Tree

-- Nullity.Family
namespace Nullity.Tree
open Polynomial Nullity.Weights
def family (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) : Tree :=
  mixed (bits m b) (fun j => if h : j < 4*m+1 then d ⟨j, h⟩ else false) (4*m+1)
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
end Nullity.Tree

-- Nullity.Split
namespace Nullity.Tree
open Polynomial Nullity.Weights
open scoped Classical
def pad {L : ℕ} (d : Fin L → Bool) (i : ℕ) := if h : i < L then d ⟨i,h⟩ else false
def splitTree (m : ℕ) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) : Tree :=
  front shrub (bits m b) (back (pad d) (4*m+1)) (4*m+1)
end Nullity.Tree

-- Nullity.Identities
namespace Nullity.Tree
open Polynomial
def pathChi : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => (path n).spec.1
variable (q : ℤ)
def branchLaw (H : Tree) : ℤ[X] := (law q H).1 - X * (law q H).2
def pathP : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => (law q (path n)).1
def deleteLaw (H : Tree) : ℤ[X] :=
  (H.children.map (fun G => (law q G).1)).prod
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
end Induced
end Nullity.Tree

-- Nullity.Concentration
namespace Nullity.Concentration
open scoped BigOperators Classical
open Finset Real
variable {ι κ K : Type}
def UnitDiff (f : (ι → K) → ℝ) : Prop :=
  ∀ (i : ι) (x y : ι → K), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1
variable [Fintype K] [Nonempty K]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {f : (ι → K) → ℝ} {t : ℝ}
end Nullity.Concentration

-- Nullity.Lipschitz
namespace Nullity.Tree
def dim (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : Tree) (d : a.V → K) : ℝ :=
  (Module.finrank K (LinearMap.ker (Matrix.toLin' (perturb a d))) : ℝ)
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
end Nullity.Tree

-- Nullity.Separation
namespace Nullity.Tree
open scoped BigOperators Classical
open Finset Nullity.Concentration
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
def tailProb (a : Tree) (x : ℝ) : ℝ :=
  ((univ.filter (fun d => x ≤ dim K a d)).card : ℝ) / Fintype.card (a.V → K)
end Nullity.Tree

-- Nullity.Variation
namespace Nullity.Tree
open scoped Classical
open Finset
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
def prob (a : Tree) (s : Set ℝ) : ℝ :=
  ((univ.filter (fun d => dim K a d ∈ s)).card : ℝ) / Fintype.card (a.V → K)
def tv (a b : Tree) := ⨆ s : Set ℝ, |prob K a s - prob K b s|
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
def oriented (b : Bool) (s t : Tree) : Prop := if b then Rise t s else Rise s t
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
end Nullity.Tree

-- Nullity.Band
namespace Nullity.Tree
def band (s : Tree) (k : ℕ) : Prop :=
  ∃ f : ℕ → Tree, f k = s ∧ ∀ i < 2*k, Rise (f i) (f (i+1))
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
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
def graft : Tree × Tree ↪ Tree :=
  ⟨fun p => link p.1 p.2, by rintro ⟨_,_⟩ ⟨_,_⟩ e; simpa using e⟩
def pool : ℕ → Finset Tree
  | 0 => ∅
  | n+1 => insert tip (((pool n) ×ˢ (pool n)).map graft)
def radius : ℝ := 1/4 + 1/8388608
def mass (b : Bool) (s : Tree) : ℝ := radius ^ s.size * (1/2:ℝ) ^ copies b s
def total (b : Bool) (n : ℕ) := ∑ s ∈ pool n, mass b s
end Nullity.Tree

-- Nullity.Typical
namespace Nullity.Tree
open Finset Filter
open scoped Classical
def scarce (b : Bool) (n k : ℕ) := (plane n).filter fun s => copies b s < k
def missed (n k : ℕ) := (plane n).filter fun s => ¬band s k
def ratio : ℝ := (1 + 1/4194304) / (4*radius)
end Nullity.Tree

-- Nullity.Endpoints
namespace Nullity.Tree
open Nullity.Weights
open scoped Classical
variable (q : ℤ)
def score (u : ℝ) (a : Tree) := mean q a - u * correction q a
def ones (x : ℕ → Bool) (n : ℕ) := ∑ i ∈ Finset.range n, (x i).toNat
def extreme (m : ℕ) (b : Bool) :=
  front shrub (fun _ => b) (back (fun _ => false) (4*m+1)) (4*m+1)
variable (K : Type) [Field K] [DecidableEq K] [Fintype K]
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
def deletedIso {n : ℕ} (g : Fin n → Fin n → Prop) (r s : Fin n) :=
  ∃ e : Fin n ≃ Fin n, e r = s ∧
    ∀ x y, x ≠ r → y ≠ r → (g x y ↔ g (e x) (e y))
end Nullity.Tree
