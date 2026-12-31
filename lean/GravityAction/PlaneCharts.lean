import GravityAction.Planes
import GravityAction.Frames

/-!
The affine choice of representatives in Lemma 5. Four partners span the
ambient space. Each compensating momentum moves parallel to its own
partner, so every prescribed bivector stays fixed, even at a = 0.
-/
noncomputable section
namespace GravityAction.PlaneCharts
open Rotations Frames Planes Intersection Submodule Finset

abbrev Leg := Option Coord
def left (i : Leg) : Fin 11 := i.elim 8 a
def right (i : Leg) : Fin 11 := i.elim 9 b
def axes (x y : Vec) : Pair →ₗ[ℝ] Vec :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y
def charts (q : Data) (i : Leg) := axes (q (left i)) (q (right i))

theorem axes_apply (x y : Vec) (z : Pair) : axes x y z = z.1 • x + z.2 • y := rfl
theorem left_apply (q : Data) (i : Leg) : charts q i (1,0) = q (left i) := by
  simp [charts,axes_apply]
theorem right_apply (q : Data) (i : Leg) : charts q i (0,1) = q (right i) := by
  simp [charts,axes_apply]

theorem four {q : Data} (h : Mixed.Full q) (j : Coord → Fin 11) (hj : Function.Injective j) :
    basis (q (j 0)) (q (j 1)) (q (j 2)) (q (j 3)) := by
  let S := univ.map (⟨j,hj⟩ : Coord ↪ Fin 11)
  have he : S.card ≤ Module.finrank ℝ Vec := by simp [S,Vec,Coord]
  let g : Coord → S := fun i => ⟨j i,by simp [S]⟩
  have ha : Function.Injective g := fun _ _ he => hj (congrArg Subtype.val he)
  have hi : LinearIndependent ℝ (fun i => q (j i)) := LinearIndependent.comp (h S he) g ha
  apply basis_iff.mpr
  have hh : (frame (q (j 0)) (q (j 1)) (q (j 2)) (q (j 3))).row = (fun i => q (j i)) := by
    funext i
    fin_cases i <;> rfl
  rwa [hh]

theorem full_span {q : Data} (h : Mixed.Full q) (j : Coord → Fin 11)
    (hj : Function.Injective j) (S : Submodule ℝ Vec) (hs : ∀ i, q (j i) ∈ S) : S = ⊤ := by
  apply top_unique
  rw [← four h j hj]
  apply span_le.mpr
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl|rfl <;> apply hs

theorem cover {q : Data} (h : Mixed.Full q) : Cover (charts q) := by
  intro i
  let f : Coord → Leg := fun k => if some k = i then none else some k
  have hf (k) : f k ≠ i := by
    unfold f
    split
    · rename_i he; rw [← he]; simp
    · assumption
  have hi : Function.Injective (fun k => right (f k)) := by
    have hr : Function.Injective right := by
      intro x y he
      cases x with
      | none => cases y with
        | none => rfl
        | some y => fin_cases y <;> contradiction
      | some x => cases y with
        | none => fin_cases x <;> contradiction
        | some y => fin_cases x <;> fin_cases y <;> first | rfl | contradiction
    intro k l he
    have hh := hr he
    unfold f at hh
    split at hh <;> split at hh
    · rename_i hk hl; exact Option.some.inj (hk.trans hl.symm)
    · contradiction
    · contradiction
    · exact Option.some.inj hh
  apply full_span h (fun k => right (f k)) hi
  intro k
  exact subset_span ⟨f k,hf k,(0,1),right_apply q _⟩

def partnerSum (q : Data) : (Leg → ℝ) →ₗ[ℝ] Vec where
  toFun t := ∑ i, t i • q (right i)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum,mul_smul]

theorem partners_span {q : Data} (h : Mixed.Full q) : LinearMap.range (partnerSum q) = ⊤ := by
  apply full_span h b (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  intro k
  refine ⟨Pi.single (some k) 1,?_⟩
  simp [partnerSum,Pi.single_apply,ite_smul,right]

def moment (q : Data) : Vec := ∑ i : Leg, q (left i)
def base : Tuple Leg := fun _ => (1,0)
def fixed : Tuple Leg := fun _ => (0,1)
def translated (t : Leg → ℝ) : Tuple Leg := fun i => (1,t i)

theorem preserve (t : Leg → ℝ) : Partners (translated t) fixed := by
  intro i
  simp [translated,fixed,det]

theorem total_translated (q : Data) (t : Leg → ℝ) :
    total (charts q) (translated t) = moment q + partnerSum q t := by
  simp [total,charts,axes_apply,translated,moment,partnerSum,sum_add_distrib]

/-- A single linear right inverse works at every first momentum. -/
theorem compensate {q : Data} (h : Mixed.Full q) :
    ∃ S : Vec →ₗ[ℝ] (Leg → ℝ), ∀ z : Vec,
      total (charts q) (translated (S (-z - moment q))) = -z := by
  obtain ⟨S,hS⟩ := LinearMap.exists_rightInverse_of_surjective (partnerSum q) (partners_span h)
  refine ⟨S,fun z => ?_⟩
  rw [total_translated,← LinearMap.comp_apply,hS,LinearMap.id_apply]
  abel


abbrev Vars := Fin 11 × Coord
abbrev Poly := MvPolynomial Vars ℝ

def flatten : Data →ₗ[ℝ] (Vars → ℝ) where
  toFun := Function.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def value (P : Poly) (q : Data) : ℝ := MvPolynomial.eval (flatten q) P

def pack (p y : Leg → Vec) (w : Vec) : Data :=
  ![p (some 0),y (some 0),p (some 1),y (some 1),p (some 2),y (some 2),
    p (some 3),y (some 3),p none,y none,w]

def repack (q : Data) (p y : Tuple Leg) : Data :=
  pack (fun i => charts q i (p i)) (fun i => charts q i (y i)) (q 10)

theorem restore (q : Data) : repack q base fixed = q := by
  simp only [repack,base,fixed,left_apply,right_apply]
  funext k
  fin_cases k <;> rfl

def tangent (q : Data) : (Leg → ℝ) →ₗ[ℝ] Data where
  toFun t := pack (fun i => t i • q (right i)) 0 0
  map_add' s t := by
    funext j
    fin_cases j <;> simp [pack,add_smul]
  map_smul' a s := by
    funext j
    fin_cases j <;> simp [pack,mul_smul]

theorem change_frame (q : Data) (t : Leg → ℝ) :
    repack q (translated t) fixed = q + tangent q t := by
  funext k
  fin_cases k <;> simp [repack,translated,fixed,pack,tangent,charts,axes_apply,left,right,a,b]

def offset (q : Data) (S : Vec →ₗ[ℝ] (Leg → ℝ)) : Vars → ℝ :=
  flatten (q + tangent q (S (-moment q)))

def linear (q : Data) (S : Vec →ₗ[ℝ] (Leg → ℝ)) : Vec →ₗ[ℝ] (Vars → ℝ) :=
  -(flatten.comp ((tangent q).comp S))

theorem affine (q : Data) (S : Vec →ₗ[ℝ] (Leg → ℝ)) (z : Vec) :
    flatten (repack q (translated (S (-z - moment q))) fixed) = offset q S + linear q S z := by
  rw [change_frame]
  simp only [offset,linear,LinearMap.neg_apply,LinearMap.comp_apply,map_add,map_neg,map_sub]
  abel

end GravityAction.PlaneCharts
