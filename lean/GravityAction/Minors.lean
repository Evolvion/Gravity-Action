import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
The polynomial quotient of Section 5, in arbitrary dimension. Removing
the anchor leaves one column more than the dimension. Cramer's rule
produces the signed minors and a common ratio. Each column is absent
from one nonzero minor, so no nonconstant denominator is possible.
-/
noncomputable section
namespace GravityAction.Minors
open MvPolynomial Finset Matrix

variable {ι σ δ : Type*}

abbrev Poly (σ : Type*) := MvPolynomial σ ℝ

/-- A common divisor cannot involve any variable omitted by at least
one nonzero entry. -/
theorem primitive (m : ι → Poly σ)
    (missing : ∀ a : σ, ∃ i, m i ≠ 0 ∧ degreeOf a (m i) = 0)
    {d : Poly σ} (hd : d ≠ 0) (h : ∀ i, d ∣ m i) : IsUnit d := by
  classical
  have he : d.vars = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,hi,ho⟩ := missing x
    obtain ⟨p,hp⟩ := h i
    have hn : p ≠ 0 := by intro hh; rw [hh,mul_zero] at hp; exact hi hp
    rw [hp,degreeOf_mul_eq hd hn] at ho
    exact (mem_vars_iff_degreeOf_ne_zero.mp hx) (by omega)
  have hc := vars_eq_empty_iff_eq_C.mp he
  have hn : d.coeff 0 ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hc
    exact hd hc
  exact hc.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C

/-- Polynomial division, with no division on a singular locus. -/
theorem quotient (m H : ι → Poly σ) (a : ι) (ha : m a ≠ 0)
    (missing : ∀ j : σ, ∃ i, m i ≠ 0 ∧ degreeOf j (m i) = 0)
    (rel : ∀ i, m a * H i = m i * H a) :
    ∃! P : Poly σ, ∀ i, H i = m i * P := by
  classical
  let _ : NormalizedGCDMonoid (Poly σ) := Classical.choice (inferInstance : Nonempty _)
  obtain ⟨d,n,hd,hn,hg⟩ := extract_gcd (m a) (H a)
  have hne := (mul_ne_zero_iff.mp (show gcd (m a) (H a) * d ≠ 0 from fun e => ha (hd.trans e)))
  have hr : IsRelPrime d n := fun _ h₁ h₂ => isUnit_of_dvd_unit (dvd_gcd h₁ h₂) hg
  have hh (i : ι) : d * H i = n * m i := by
    apply mul_left_cancel₀ hne.1
    rw [← mul_assoc,← hd,rel,← mul_assoc,← hn,mul_comm]
  have hu := primitive m missing hne.2 (fun i =>
    hr.dvd_of_dvd_mul_left (show d ∣ n * m i from ⟨H i,(hh i).symm⟩))
  obtain ⟨P,hP⟩ := hu.dvd (a := n)
  have he (i : ι) : H i = m i * P := by
    apply mul_left_cancel₀ hne.2
    rw [hh,hP]
    ring
  exact ⟨P,he,fun Q hQ => mul_left_cancel₀ ha ((hQ a).symm.trans (he a))⟩

variable [Fintype δ] [DecidableEq δ]

theorem absent (M : Matrix δ δ (Poly σ)) (a : σ)
    (h : ∀ i j, degreeOf a (M i j) = 0) : degreeOf a M.det = 0 := by
  rw [Matrix.det_apply']
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro τ _
  apply (degreeOf_mul_le _ _ _).trans
  have hc (z : ℤ) : degreeOf a (z : Poly σ) = 0 := by
    simpa using degreeOf_C (z:ℝ) a
  rw [hc,zero_add]
  exact (degreeOf_prod_le _ _ _).trans (by simp [h])

abbrev Columns (δ : Type*) := Poly (Option δ × δ)

def col (i : Option δ) (k : δ) : Columns δ := X (i,k)
def block (δ : Type*) : Matrix δ δ (Columns δ) := Matrix.of fun k i => col (some i) k

/-- The extra free column is none. For the other slots its Cramer
replacement has the minus sign from moving it to the other side. -/
def minor : Option δ → Columns δ
  | none => (block δ).det
  | some i => -((block δ).updateCol i (col none)).det

def specialize (v : δ → ℝ) : Option δ × δ → ℝ
  | (none,k) => v k
  | (some i,k) => if k = i then 1 else 0

def test (v : δ → ℝ) : Columns δ →+* ℝ := eval (specialize v)

theorem identity (v : δ → ℝ) : (test v).mapMatrix (block δ) = 1 := by
  ext i j
  change eval (specialize v) (X (some j,i)) = _
  rw [eval_X,Matrix.one_apply]
  rfl

theorem nonzero (i : Option δ) : minor i ≠ 0 := by
  intro hn
  cases i with
  | none =>
    have he := congrArg (test (0 : δ → ℝ)) hn
    rw [minor,RingHom.map_det,identity,det_one,map_zero] at he
    exact one_ne_zero he
  | some i =>
    let v (k : δ) : ℝ := if k = i then 1 else 0
    have hu : (test v).mapMatrix ((block δ).updateCol i (col none)) = 1 := by
      ext k j
      change eval (specialize v) ((block δ).updateCol i (col none) k j) = _
      by_cases hj : j = i
      · subst j
        simp [col,specialize,v,Matrix.one_apply]
      · simp [hj,block,col,specialize,Matrix.one_apply]
    have he := congrArg (test v) hn
    rw [minor,map_neg,RingHom.map_det,hu,det_one,map_zero] at he
    exact neg_ne_zero.mpr one_ne_zero he

theorem missing (j : Option δ × δ) : degreeOf j (minor j.1) = 0 := by
  rcases j with ⟨i,k⟩
  cases i with
  | none =>
    refine absent _ _ fun a b => degreeOf_X_of_ne ?_
    simp
  | some i =>
    change degreeOf (some i,k) (-((block δ).updateCol i (col none)).det) = 0
    rw [degreeOf_neg]
    apply absent
    intro a b
    rw [Matrix.updateCol_apply]
    split
    · exact degreeOf_X_of_ne (by simp)
    · rename_i h
      exact degreeOf_X_of_ne (by simp [Ne.symm h])

theorem cramer_identity (M : Matrix δ δ (Columns δ)) (x : δ → Columns δ) :
    M.cramer (M.mulVec x) = M.det • x := by
  rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

/-- The anchor has been eliminated, so the remaining columns are free.
The momentum identity is imposed on their real evaluations. -/
theorem signed (H : Option δ → Columns δ)
    (h : ∀ p : Option δ → δ → ℝ, ∑ i, eval (Function.uncurry p) (H i) • p i = 0) :
    ∃! P : Columns δ, ∀ i, H i = minor i * P := by
  apply quotient minor H none (nonzero _)
    (fun j => ⟨j.1,nonzero _,missing j⟩)
  let x (i : δ) := H (some i)
  have he : (block δ).mulVec x = (-H none) • col none := by
    funext k
    apply MvPolynomial.funext
    intro u
    have hu := congrFun (h (Function.curry u)) k
    rw [Fintype.sum_option] at hu
    simp only [Pi.add_apply, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      Function.uncurry_curry,Function.curry] at hu
    rw [Matrix.mulVec,dotProduct]
    simp [block,col,map_sum,x,mul_comm (u _)]
    exact eq_neg_of_add_eq_zero_right hu
  have hc := cramer_identity (block δ) x
  rw [he,map_smul] at hc
  intro i
  cases i with
  | none => rfl
  | some i =>
    have hh := congrFun hc i
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,cramer_apply] at hh
    change (block δ).det * x i = -((block δ).updateCol i (col none)).det * H none
    rw [← hh]
    ring

omit [Fintype δ] [DecidableEq δ] in
theorem component {f : Poly σ} {n : ℕ} (h : IsHomogeneous f n) (p : Poly σ) (m : ℕ) :
    homogeneousComponent (n + m) (f*p) = f * homogeneousComponent m p := by
  classical
  ext d
  rw [coeff_homogeneousComponent,coeff_mul,coeff_mul]
  have hd (x : (σ →₀ ℕ) × (σ →₀ ℕ)) (hx : x ∈ antidiagonal d)
      (hn : f.coeff x.1 ≠ 0) : d.degree = n + x.2.degree := by
    have hh : x.1.degree = n := by
      by_contra hne
      exact hn (h.coeff_eq_zero hne)
    rw [← mem_antidiagonal.mp hx,map_add,hh]
  split
  · rename_i he
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hn : f.coeff x.1 = 0
    · simp [hn]
    have hm := Nat.add_left_cancel ((hd x hx hn).symm.trans he)
    rw [coeff_homogeneousComponent,ite_eq_left hm]
  · rename_i he
    symm
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hn : f.coeff x.1 = 0
    · simp [hn]
    have hm : x.2.degree ≠ m := fun e => he ((hd x hx hn).trans (congrArg (n + ·) e))
    simp [coeff_homogeneousComponent,hm]

theorem degree : (minor (δ := δ) none).IsHomogeneous (Fintype.card δ) := by
  rw [minor,Matrix.det_apply']
  apply IsHomogeneous.sum
  intro τ _
  let f (i : δ) := block δ (τ i) i
  have hh : (∏ i, f i).IsHomogeneous (Fintype.card δ) := by
    simpa using IsHomogeneous.prod univ f (fun _ => 1) (fun _ _ => isHomogeneous_X ℝ _)
  simpa using hh.C_mul (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℝ)

/-- The four-dimensional degree-16 symbol has one degree-12 polynomial
quotient. The equation for the anchor-free columns suffices. -/
theorem twelve (H : Option (Fin 4) → Columns (Fin 4))
    (h : ∀ p : Option (Fin 4) → Fin 4 → ℝ, ∑ i, eval (Function.uncurry p) (H i) • p i = 0)
    (ht : (H none).IsHomogeneous 16) :
    ∃ P : Columns (Fin 4), P.IsHomogeneous 12 ∧ ∀ i, H i = minor i * P := by
  obtain ⟨P,hP,_⟩ := signed H h
  refine ⟨P,?_,hP⟩
  have hh : homogeneousComponent 12 P = P := by
    apply mul_left_cancel₀ (nonzero (δ := Fin 4) none)
    rw [← component degree,← hP]
    exact homogeneousComponent_eq_self ht
  exact hh ▸ homogeneousComponent_isHomogeneous 12 P

end GravityAction.Minors
