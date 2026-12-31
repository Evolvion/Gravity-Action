import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The assignment of labelled inputs to gradient columns in Appendices A,
C and E. The mixed coefficient uses each permutation once. The scalar
rows with consecutive powers give the second determinant.
-/
noncomputable section
namespace GravityAction.Assignments
open Matrix Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

theorem mixed (F : V [⋀^Fin n]→ₗ[ℝ] ℝ) (K : Fin n → V) (p : Fin n → Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), F (fun i => p (σ i) i • K (σ i))) =
      (Matrix.of p).det * F K := by
  rw [Matrix.det_apply',Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  have hh := F.map_smul_univ (fun i => p (σ i) i) (K ∘ σ)
  change F (fun i => p (σ i) i • (K ∘ σ) i) = _
  rw [hh,F.map_perm]
  simp [Units.smul_def,zsmul_eq_mul]
  ring

def rows (N : ℕ) (y ρ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => (-y i)^(N+j.val) * ρ i

theorem scalar_det (N : ℕ) (y ρ : Fin n → ℝ) :
    (rows N y ρ).det =
      (∏ i, (-y i)^N * ρ i) * (vandermonde (-y)).det := by
  have he : rows N y ρ = Matrix.of fun j i => ((-y i)^N * ρ i) * (vandermonde (-y))ᵀ j i := by
    ext j i
    simp [rows,vandermonde_apply,pow_add]
    ring
  rw [he,det_mul_row,det_transpose]

theorem nonzero (N : ℕ) {y ρ : Fin n → ℝ} (hy : ∀ i, y i ≠ 0)
    (hi : Function.Injective y) (hr : ∀ i, ρ i ≠ 0) : (rows N y ρ).det ≠ 0 := by
  rw [scalar_det]
  apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (hy i))) (hr i))
  exact det_vandermonde_ne_zero_iff.mpr fun i j he => hi (neg_injective he)

def norms : Fin 5 → ℝ := ![28,-1,4,9,16]

/-- With the two-wave mixed contraction supplied as -16, the two
remaining determinants in Proposition E1 are nonzero. -/
theorem even_witness :
    (-16:ℝ) * (Matrix.diagonal (![1,2,3,4] : Fin 4 → ℝ)).det *
      (rows 0 norms (fun i => 3 * norms i)).det ≠ 0 := by
  have hn : ∀ i, norms i ≠ 0 := by intro i; fin_cases i <;> norm_num [norms]
  have hi : Function.Injective norms := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [norms] at h
  apply mul_ne_zero _ (nonzero 0 hn hi (fun i => mul_ne_zero (by norm_num) (hn i)))
  rw [Matrix.det_diagonal]
  exact mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr
    (by intro i _; fin_cases i <;> norm_num))

end GravityAction.Assignments
