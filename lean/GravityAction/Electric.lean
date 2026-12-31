import GravityAction.Calibration
import GravityAction.Rotations

/-!
Direct curvature calculation in the unit timelike frame, signature (-+++).
Spatial inputs have vanishing time row and column. The sign of the response
is opposite to the Hessian because the variation is in the covariant metric.
-/
noncomputable section
namespace GravityAction.Electric
open Spatial Matrix Calibration Rotations

def p : Vec := Fin.cases 1 (fun _ => 0)
def η : Vec := Fin.cases (-1) (fun _ => 1)
def g (i j : Coord) : ℝ := if i = j then η i else 0
def h (A : Mat) (i j : Coord) : ℝ :=
  Fin.cases 0 (fun a => Fin.cases 0 (A a) j) i

def R (A : Mat) (a b c d : Coord) : ℝ :=
  (p a * p c * h A b d + p b * p d * h A a c -
   p a * p d * h A b c - p b * p c * h A a d) / 2

def ric (A : Mat) (b d : Coord) := ∑ a, η a * R A a b a d
def scal (A : Mat) := ∑ a, η a * ric A a a
def C (A : Mat) (a b c d : Coord) : ℝ :=
  R A a b c d - (g a c * ric A b d - g a d * ric A b c -
    g b c * ric A a d + g b d * ric A a c) / 2 +
    scal A * (g a c * g b d - g a d * g b c) / 6

theorem component (A : Mat) (i j : Axis) : R A 0 i.succ 0 j.succ = A i j / 2 := by
  simp [R,p,h]

theorem ricci (A : Mat) :
    ric A 0 0 = A.trace / 2 ∧
    (∀ i : Axis, ric A 0 i.succ = 0 ∧ ric A i.succ 0 = 0) ∧
    (∀ i j : Axis, ric A i.succ j.succ = -A i j / 2) := by
  simp [ric,Fin.sum_univ_succ,Coord,R,h,η,p,Matrix.trace,Axis]
  constructor
  · ring
  · intros; ring

theorem curvature (A : Mat) : scal A = -A.trace := by
  obtain ⟨h₀,_,h₁⟩ := ricci A
  simp only [scal,Coord,Fin.sum_univ_succ,h₀,h₁]
  have hη (i : Axis) : η i.succ = 1 := rfl
  simp only [hη, show η 0 = -1 from rfl]
  simp [Matrix.trace,Fin.sum_univ_succ,Axis]
  ring

theorem electric (A : Mat) (i j : Axis) : C A 0 i.succ 0 j.succ = -weyl A i j / 4 := by
  obtain ⟨h₀,hm,h₁⟩ := ricci A
  simp [C,component,curvature,g,η,h₀,h₁,Ne.symm (Fin.succ_ne_zero j),weyl,model_apply,Matrix.one_apply]
  split_ifs <;> ring

theorem magnetic (A : Mat) (i j k : Axis) :
    C A 0 i.succ j.succ k.succ = 0 ∧ C A j.succ k.succ 0 i.succ = 0 := by
  have hm := (ricci A).2.1
  simp [C,R,p,g,Ne.symm (Fin.succ_ne_zero j),Ne.symm (Fin.succ_ne_zero k),(hm j).1,(hm k).1,(hm j).2,(hm k).2]

def u (i : Axis) : Coord := (i+1).succ
def v (i : Axis) : Coord := (i+2).succ

theorem space_block (A : Mat) (i j k l : Axis) :
    C A i.succ j.succ k.succ l.succ =
      ((if i = k then A j l else 0) - (if i = l then A j k else 0) -
       (if j = k then A i l else 0) + (if j = l then A i k else 0)) / 4 -
      A.trace * ((if i = k ∧ j = l then 1 else 0) -
        (if i = l ∧ j = k then 1 else 0)) / 6 := by
  simp only [C,R,p,Fin.cases_succ,g,η,Fin.succ_inj,(ricci A).2.2,curvature]
  split_ifs <;> first | (exfalso; tauto) | ring

theorem complementary {A : Mat} (hA : A.IsSymm) (i j : Axis) :
    C A (u i) (v i) (u j) (v j) = weyl A i j / 4 := by
  unfold u v
  rw [space_block,weyl,model_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.one_apply, Matrix.trace, Fin.sum_univ_succ, Axis,
      hA.apply 0 1,hA.apply 0 2,hA.apply 1 2] <;> ring

def pair (z : Coord → Coord → ℝ) := ∑ i, ∑ j, η i * η j * z i j

theorem pair_formula {z : Coord → Coord → ℝ}
    (hs : ∀ i j, z i j = z j i) (hz : ∀ i, z i i = 0) :
    pair z = 2 * ∑ i : Axis, (z (u i) (v i) - z 0 i.succ) := by
  simp only [pair,Axis,Coord,Fin.sum_univ_succ,η,Fin.cases_zero,Fin.cases_succ]
  norm_num [u,v,Axis,hz]
  linarith [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]


theorem skew (A : Mat) (a b c d : Coord) :
    C A a b c d = - C A b a c d ∧ C A a b c d = - C A a b d c := by
  constructor <;> unfold C R <;> ring

def inner (A B : Mat) (i j : Coord) : ℝ :=
  pair fun k l => C A i j k l * C B i j k l

def weylHessian (A B : Mat) := 2 * pair (inner A B)

theorem inner_formula (A B : Mat) (i j : Coord) :
    inner A B i j = 2 * ∑ k : Axis,
      (C A i j (u k) (v k) * C B i j (u k) (v k) -
       C A i j 0 k.succ * C B i j 0 k.succ) := by
  apply pair_formula
  · intro k l
    rw [(skew A i j k l).2,(skew B i j k l).2,neg_mul_neg]
  · intro k
    rw [show C A i j k k = 0 by linarith [(skew A i j k k).2],zero_mul]

theorem outer_formula (A B : Mat) :
    pair (inner A B) = 2 * ∑ i : Axis, (inner A B (u i) (v i) - inner A B 0 i.succ) := by
  apply pair_formula
  · intro i j
    have hh (k l : Coord) : C A i j k l * C B i j k l = C A j i k l * C B j i k l := by
      rw [(skew A i j k l).1,(skew B i j k l).1,neg_mul_neg]
    simp only [inner,hh]
  · intro i
    have hh (k l : Coord) : C A i i k l = 0 := by linarith [(skew A i i k l).1]
    simp [inner,pair,hh]

/-- Full Lorentz contraction of the two linearized Weyl curvatures.
The factor two is from the mixed second derivative of the square. -/
theorem hessian {A B : Mat} (hA : A.IsSymm) (hB : B.IsSymm) :
    weylHessian A B = contract (weyl A) (weyl B) := by
  have hm (M : Mat) (i j : Axis) :
      C M 0 i.succ (u j) (v j) = 0 ∧ C M (u j) (v j) 0 i.succ = 0 :=
    magnetic M i _ _
  rw [weylHessian,outer_formula]
  simp only [inner_formula,electric,complementary hA,complementary hB,
    fun M i j => (hm M i j).1,fun M i j => (hm M i j).2,contract]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem scalar_sign (A B : Mat) :
    contract A (scalarSquare B) = -(2 * scal A * scal B) := by
  simp [contract,scalarSquare,model_apply,curvature,Matrix.one_apply,
    Matrix.trace,Axis,Fin.sum_univ_succ]
  ring

theorem weyl_sign {A B : Mat} (hA : A.IsSymm) (hB : B.IsSymm) :
    contract A (weyl B) = -weylHessian A B := by
  rw [hessian hA hB]
  simp [contract,weyl,model_apply,Matrix.one_apply,Matrix.trace,Axis,Fin.sum_univ_succ]
  ring


/-- Equation (TT) in the unit rest frame, with the normalization computed
directly from the linearized curvature. -/
theorem calibration {A : Mat} (hA : A.IsSymm) (ha : A ≠ 0) (ht : A.trace = 0) :
    weylHessian A A = contract A A ∧ 0 < weylHessian A A ∧
    scal A = 0 ∧ readWeyl weyl A = 1 ∧ readWeyl scalarSquare A = 0 := by
  have hw : weyl A = -A := by simp [weyl,model_apply,ht]
  have hw' : weylHessian A A = contract A A := by
    rw [hessian hA hA,hw]
    simp [contract]
  have hs : scal A = 0 := by simp [curvature,ht]
  refine ⟨hw', hw'.symm ▸ positive ha, hs, ?_, ?_⟩
  · rw [readWeyl,weyl_sign hA hA,neg_neg,hw',div_self (positive ha).ne']
  · rw [readWeyl,scalar_sign,hs]
    ring


end GravityAction.Electric
