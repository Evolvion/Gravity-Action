import GravityAction.Orbit
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Module

/-!
Infinitesimal rotations in complementary coordinate planes in four dimensions.
A frame has the three pairs (01,23), (02,31), (03,12) of bivectors.
For a chosen pair, call its members r,s and the next pairs a,b and c,d.

The proof below works directly over ℝ, including indefinite signatures.
It uses only the generator action on symmetric products of these six
bivectors, and allows a quotient by relations (in particular Bianchi).
-/
noncomputable section
namespace GravityAction.Axes
open Submodule Module Orbit

abbrev Axis := Fin 3
abbrev Face := Axis × Bool
abbrev Weight := Axis → Bool → ℝ

def r (i : Axis) : Face := (i,false)
def s (i : Axis) : Face := (i,true)
def a (i : Axis) : Face := (i+1,false)
def b (i : Axis) : Face := (i+1,true)
def c (i : Axis) : Face := (i+2,false)
def d (i : Axis) : Face := (i+2,true)

/-- Rotate in the first (false) or the complementary (true) plane.
The nonzero weights are ratios of diagonal metric entries. -/
def turn (w : Weight) (i : Axis) (k : Bool) (x : Face) : ℝ × Face :=
  if x.1 = i then (0,x)
  else if x.1 = i+1 then (if x.2 then w i k else 1, (i+2, x.2 == k))
  else (if x.2 == k then -1 else -w i k, (i+1, x.2 == k))

theorem face_cases (i : Axis) (x : Face) :
    x = r i ∨ x = s i ∨ x = a i ∨ x = b i ∨ x = c i ∨ x = d i := by
  rcases x with ⟨j,t⟩
  fin_cases i <;> fin_cases j <;> cases t <;> decide

theorem turn_table (w : Weight) (i : Axis) :
    turn w i false (a i) = (1,d i) ∧ turn w i false (b i) = (w i false,c i) ∧
    turn w i false (c i) = (-1,b i) ∧ turn w i false (d i) = (-w i false,a i) ∧
    turn w i true (a i) = (1,c i) ∧ turn w i true (b i) = (w i true,d i) ∧
    turn w i true (c i) = (-w i true,a i) ∧ turn w i true (d i) = (-1,b i) := by
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h3 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  simp [a,b,c,d,turn,h1,h2,h3]

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]

/-- Images of symmetric products, with no linear independence assumed. -/
structure Products (V : Type*) [AddCommGroup V] [Module ℝ V] where
  P : Face → Face → V
  sym : ∀ i j, P i j = P j i
  gen : span ℝ (Set.range (Function.uncurry P)) = ⊤

/-- Infinitesimal action by the product rule. -/
def delta (p : Products V) (w : Weight) (i : Axis) (k : Bool) (x y : Face) : V :=
  (turn w i k x).1 • p.P (turn w i k x).2 y +
  (turn w i k y).1 • p.P x (turn w i k y).2

def Invariant (p : Products V) (w : Weight) (i : Axis) (f : V →ₗ[ℝ] Z) : Prop :=
  ∀ k x y, f (delta p w i k x y) = 0

variable {p : Products V} {w : Weight} {i : Axis} {f : V →ₗ[ℝ] Z}

theorem diagonal_zero {z : Z} (h : z + z = 0) : z = 0 := by
  have e : (2 : ℝ) • z = 0 := by rw [two_smul, h]
  exact (smul_eq_zero.mp e).resolve_left two_ne_zero

/-- Any cross term between the fixed pair and the four moving faces
belongs to the image of one of the two generators. -/
theorem Invariant.cross (h : Invariant p w i f) (hw : w i false ≠ 0) (x : Face) (hx : x.1 = i) :
    f (p.P x (a i)) = 0 ∧ f (p.P x (b i)) = 0 ∧
    f (p.P x (c i)) = 0 ∧ f (p.P x (d i)) = 0 := by
  obtain ⟨ma,_,mc,md,na,_,_,_⟩ := turn_table w i
  have hx' (k : Bool) : turn w i k x = (0,x) := by simp [turn, hx]
  refine ⟨?_,?_,?_,?_⟩
  · have hh := h false x (d i)
    simpa [delta, hx', md, hw] using hh
  · simpa [delta,hx',mc] using h false x (c i)
  · simpa [delta,hx',na] using h true x (a i)
  · simpa [delta,hx',ma] using h false x (a i)


/-- The images of just five products determine an invariant linear map.
This bound is enough in the 21-dimensional space before imposing Bianchi. -/
theorem Invariant.five (h : Invariant p w i f) (hw : w i false ≠ 0)
    (rr : f (p.P (r i) (r i)) = 0) (rs : f (p.P (r i) (s i)) = 0)
    (ss : f (p.P (s i) (s i)) = 0) (aa : f (p.P (a i) (a i)) = 0)
    (ab : f (p.P (a i) (b i)) = 0) : f = 0 := by
  obtain ⟨ma,mb,mc,md,na,_,nc,nd⟩ := turn_table w i
  obtain ⟨ra,rb,rc,rd⟩ := h.cross hw (r i) rfl
  obtain ⟨sa,sb,sc,sd⟩ := h.cross hw (s i) rfl
  have ad : f (p.P (a i) (d i)) = 0 := by
    apply diagonal_zero
    simpa [delta,ma,p.sym (d i) (a i)] using h false (a i) (a i)
  have ac : f (p.P (a i) (c i)) = 0 := by
    apply diagonal_zero
    simpa [delta,na,p.sym (c i) (a i)] using h true (a i) (a i)
  have bc : f (p.P (b i) (c i)) = 0 := by
    apply diagonal_zero
    rw [← neg_eq_zero]
    simpa [delta,mc,p.sym (c i) (b i)] using h false (c i) (c i)
  have bd : f (p.P (b i) (d i)) = 0 := by
    apply diagonal_zero
    rw [← neg_eq_zero]
    simpa [delta,nd,p.sym (d i) (b i)] using h true (d i) (d i)
  have cc : f (p.P (c i) (c i)) = 0 := by
    simpa [delta,na,nc,aa] using h true (a i) (c i)
  have dd : f (p.P (d i) (d i)) = 0 := by
    simpa [delta,ma,md,aa] using h false (a i) (d i)
  have cd : f (p.P (c i) (d i)) = 0 := by
    simpa [delta,ma,mc,ab,p.sym (d i) (c i)] using h false (a i) (c i)
  have bb : f (p.P (b i) (b i)) = 0 := by
    simpa [delta,mb,mc,cc] using h false (b i) (c i)
  suffices hh : (⊤ : Submodule ℝ V) ≤ LinearMap.ker f from
    LinearMap.ext fun _ => hh Submodule.mem_top
  rw [← p.gen]
  apply span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change f (p.P x y) = 0
  rcases face_cases i x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases face_cases i y with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | assumption | rwa [p.sym]



/-- Use a quotient of the image, so no independence of the five
surviving vectors is required. -/
theorem Invariant.rank (h : Invariant p w i f) (hw : w i false ≠ 0) :
    finrank ℝ (LinearMap.range f) ≤ 5 := by
  let v : Fin 5 → Z := ![f (p.P (r i) (r i)), f (p.P (r i) (s i)),
    f (p.P (s i) (s i)), f (p.P (a i) (a i)), f (p.P (a i) (b i))]
  let U := span ℝ (Set.range v)
  have he (j : Fin 5) : U.mkQ (v j) = 0 :=
    (Submodule.Quotient.mk_eq_zero U).mpr (subset_span (Set.mem_range_self j))
  have hi : Invariant p w i (U.mkQ.comp f) := by
    intro k x y
    rw [LinearMap.comp_apply, h k x y, map_zero]
  have hz := hi.five hw (he 0) (he 1) (he 2) (he 3) (he 4)
  have hl : LinearMap.range f ≤ U := by
    rintro z ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero U).mp
      (show (U.mkQ.comp f) x = 0 by rw [hz]; rfl)
  have : Module.Finite ℝ U := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  have hU : finrank ℝ U ≤ 5 := (finrank_range_le_card v).trans (by simp)
  exact (finrank_mono hl).trans hU



/-- Linear combinations of products and their infinitesimal rotations.
The coefficients need not be symmetric, since P already is. -/
def combine (F : Face → Face → V) : ((Face × Face) → ℝ) →ₗ[ℝ] V where
  toFun t := ∑ x, t x • F x.1 x.2
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum, mul_smul]

theorem combine_one (F : Face → Face → V) (x y : Face) :
    combine F (Pi.single (x,y) 1) = F x y := by
  simp [combine, Pi.single_apply, ite_smul]

/-- Horizontality at every point of the product space, for the six
coordinate rotations. Only infinitesimal data are required. -/
def Basic (p : Products V) (w : Weight) (L : Pencil V) : Prop :=
  ∀ i k t, (L (combine p.P t)).curryLeft (combine (delta p w i k) t) = 0

variable {L : Pencil V}

theorem Basic.single (h : Basic p w L) (i : Axis) (k : Bool) (x y : Face) :
    (L (p.P x y)).curryLeft (delta p w i k x y) = 0 := by
  simpa only [combine_one] using h i k (Pi.single (x,y) 1)

theorem Basic.exchange (h : Basic p w L) (i : Axis) (k : Bool) (x y u v : Face) :
    (L (p.P x y)).curryLeft (delta p w i k u v) +
      (L (p.P u v)).curryLeft (delta p w i k x y) = 0 := by
  have he := h i k (Pi.single (x,y) 1 + Pi.single (u,v) 1)
  simp only [map_add, combine_one, AlternatingMap.curryLeft_add, LinearMap.add_apply,
    h.single, zero_add, add_zero] at he
  rw [add_comm]
  exact he

variable [FiniteDimensional ℝ V]

/-- A six-form fixed by the two rotations in a complementary pair is
zero when its first contraction kills their images. -/
theorem six (hw : w i false ≠ 0) (X : V [⋀^Fin 6]→ₗ[ℝ] ℝ)
    (h : Invariant p w i X.curryLeft) : X = 0 := by
  by_contra hn
  have := h.rank hw
  have := sixRank X hn
  omega

/-- All products within the fixed pair give zero. -/
theorem Basic.fixed (h : Basic p w L) (hw : ∀ i k, w i k ≠ 0) (i : Axis)
    {x y : Face} (hx : x.1 = i) (hy : y.1 = i) : L (p.P x y) = 0 := by
  apply six (p := p) (hw i false)
  intro k u v
  have hz : delta p w i k x y = 0 := by simp [delta,turn,hx,hy]
  simpa [hz] using h.exchange i k x y u v

/-- For every point of evaluation, all twelve products between different
pairs are in the kernel of the first contraction. -/
theorem Basic.mixed (h : Basic p w L) (hw : ∀ i k, w i k ≠ 0)
    (u v : Face) (i : Axis) :
    let F := (L (p.P u v)).curryLeft
    F (p.P (a i) (c i)) = 0 ∧ F (p.P (a i) (d i)) = 0 ∧
    F (p.P (b i) (c i)) = 0 ∧ F (p.P (b i) (d i)) = 0 := by
  have he (k : Bool) (x : Face) :
      (L (p.P u v)).curryLeft (delta p w i k x x) = 0 := by
    have hh := h.exchange i k u v x x
    rw [h.fixed hw x.1 rfl rfl] at hh
    simpa using hh
  obtain ⟨ma,mb,_,_,na,nb,_,_⟩ := turn_table w i
  refine ⟨diagonal_zero ?_, diagonal_zero ?_, diagonal_zero ?_, diagonal_zero ?_⟩
  · simpa [delta, na, p.sym (c i) (a i)] using he true (a i)
  · simpa [delta, ma, p.sym (d i) (a i)] using he false (a i)
  · have hh := he false (b i)
    simp only [delta, mb, p.sym (c i) (b i), ← smul_add, map_smul, map_add] at hh
    exact (smul_eq_zero.mp hh).resolve_left (hw _ _)
  · have hh := he true (b i)
    simp only [delta, nb, p.sym (d i) (b i), ← smul_add, map_smul, map_add] at hh
    exact (smul_eq_zero.mp hh).resolve_left (hw _ _)



theorem Basic.off (h : Basic p w L) (hw : ∀ i k, w i k ≠ 0)
    (u v x y : Face) (hne : x.1 ≠ y.1) : (L (p.P u v)).curryLeft (p.P x y) = 0 := by
  have pair (j : Axis) (e f : Bool) :
      (L (p.P u v)).curryLeft (p.P (j,e) (j+1,f)) = 0 := by
    have hh := h.mixed hw u v (j+2)
    have h1 : j+2+1 = j := by fin_cases j <;> decide
    have h2 : j+2+2 = j+1 := by fin_cases j <;> decide
    simp only [a,b,c,d,h1,h2] at hh
    obtain ⟨ac,ad,bc,bd⟩ := hh
    cases e <;> cases f <;> assumption
  rcases x with ⟨j,e⟩
  rcases y with ⟨l,f⟩
  change j ≠ l at hne
  have hr : j = l ∨ l = j+1 ∨ j = l+1 := by fin_cases j <;> fin_cases l <;> decide
  rcases hr with he|rfl|rfl
  · exact False.elim (hne he)
  · exact pair _ _ _
  · rw [p.sym (l+1,e) (l,f)]
    exact pair l f e

/-- Coordinate form of Lemma 14. For any nonzero metric weights, every
horizontal six-form with coefficients linear in the point vanishes.
The products may satisfy Bianchi and need only span the space. -/
theorem Basic.vanishes (h : Basic p w L) (hw : ∀ i k, w i k ≠ 0) : L = 0 := by
  suffices hh : (⊤ : Submodule ℝ V) ≤ LinearMap.ker L from
    LinearMap.ext fun _ => hh Submodule.mem_top
  rw [← p.gen]
  apply span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change L (p.P x y) = 0
  let i := x.1
  apply six (p := p) (hw i false)
  intro k u v
  have hx : turn w i k x = (0,x) := by simp [turn,i]
  have hz : (L (p.P u v)).curryLeft (delta p w i k x y) = 0 := by
    rw [delta, hx, zero_smul, zero_add, map_smul]
    by_cases hy : y.1 = i
    · simp [turn, hy]
    have hn : i ≠ (turn w i k y).2.1 := by
      have hn' : ∀ j : Axis, j ≠ j+1 ∧ j ≠ j+2 := by decide
      simp only [turn, hy, ↓reduceIte]
      split
      · exact (hn' i).2
      · exact (hn' i).1
    rw [h.off hw u v x _ hn, smul_zero]
  have hh := h.exchange i k x y u v
  rwa [hz, add_zero] at hh


end GravityAction.Axes
