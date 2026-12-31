import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
Square-free extraction for the formal twelve-wave test. Work after taking
the adjoint on the variation and the zero Fourier component. Repeated
labels and nonlinear terms in both the variation and the multiplier are
allowed. Coefficients already involve ordinary partial derivatives.
-/
noncomputable section
namespace GravityAction.Exchange
open MvPolynomial Finset

abbrev Leg := Fin 12
abbrev Power := Leg →₀ ℕ
abbrev Poly := MvPolynomial Leg ℝ

def full : Power := Finsupp.equivFunOnFinite.symm fun _ => 1
def rest (i : Leg) : Power := Finsupp.equivFunOnFinite.symm fun j => if i = j then 0 else 1

theorem restore (i : Leg) : rest i + Finsupp.single i 1 = full := by
  ext j
  simp [rest,full,Finsupp.single_apply]
  split <;> simp

/-- All twelve choices of the varied field recover the same coefficient
of a putative action. Partial differentiation precedes extraction. -/
theorem derivative (S : Poly) (i : Leg) : (pderiv i S).coeff (rest i) = S.coeff full := by
  rw [coeff_pderiv,restore]
  simp [rest]

def ThroughTen (P : Poly) : Prop :=
  ∀ d : Power, d ≤ full → d.degree ≤ 10 → P.coeff d = 0

theorem degree (i : Leg) : (rest i).degree = 11 := by
  have hh := congrArg Finsupp.degree (restore i)
  have he : full.degree = 12 := by
    rw [Finsupp.degree_eq_sum]
    simp [full,Leg]
  rw [map_add,he,Finsupp.degree_single] at hh
  omega

/-- If the equation vanishes through degree ten on distinct labels,
only the constant multiplier can contribute at a missing-label monomial. -/
theorem product (M : Poly) {P : Poly} (h : ThroughTen P) (i : Leg) :
    (M*P).coeff (rest i) = M.coeff 0 * P.coeff (rest i) := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (0,rest i) (by simp)]
  intro a ha hn
  obtain ⟨b,d⟩ := a
  change M.coeff b * P.coeff d = 0
  have he : b+d = rest i := mem_antidiagonal.mp ha
  have hd : d ≤ full := by
    rw [← restore i,← he]
    exact le_trans le_add_self (le_self_add)
  have hb : b ≠ 0 := by
    intro hz
    rw [hz,zero_add] at he
    exact hn (Prod.ext hz he)
  have hh : b.degree + d.degree = 11 := by rw [← map_add,he,degree]
  have hp : b.degree ≠ 0 := fun h₀ => hb ((Finsupp.degree_eq_zero_iff b).mp h₀)
  rw [h d hd (by omega),mul_zero]

variable {ι : Type*} [Fintype ι]

/-- At each label i, U is the differentiated metric and V its image under
the adjoint. The index ranges over the tensor components in the pairing. -/
structure Family (ι : Type*) (c : ℝ) where
  U : Leg → ι → Poly
  V : Leg → ι → Poly
  E : ι → Poly
  J : ι → Poly
  einstein : ∀ a, ThroughTen (E a)
  correction : ∀ a, ThroughTen (J a)
  free : ∀ i a, (V i a).coeff 0 = c * (U i a).coeff 0

variable {c γ : ℝ}

def Family.test (F : Family ι c) (i : Leg) :=
  ∑ a, (F.U i a).coeff 0 * (F.J a).coeff (rest i)

def Family.pair (F : Family ι c) (γ : ℝ) (i : Leg) :=
  ∑ a, ((F.V i a - C c * F.U i a) * F.E a + C γ * (F.V i a * F.J a))

theorem Family.reduce (F : Family ι c) (γ : ℝ) (i : Leg) :
    (F.pair γ i).coeff (rest i) = γ * c * F.test i := by
  rw [Family.pair,coeff_sum,Family.test,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,product _ (F.einstein a),AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_C_mul,
    coeff_C_mul,product _ (F.correction a),F.free]
  ring

/-- An unequal pair rules out even a polynomial whose extracted
derivatives match only at the tested monomials. -/
theorem Family.obstruction (F : Family ι c) (hc : c ≠ 0) (hg : γ ≠ 0)
    {i j : Leg} (hne : F.test i ≠ F.test j) :
    ¬ ∃ S : Poly, ∀ k, (pderiv k S).coeff (rest k) = (F.pair γ k).coeff (rest k) := by
  rintro ⟨S,h⟩
  have he (k : Leg) := h k
  simp only [derivative,F.reduce] at he
  exact hne (mul_left_cancel₀ (mul_ne_zero hg hc) ((he i).symm.trans (he j)))

/-- The arithmetic input may be just the two residues. -/
theorem certificate (x y : ℤ) (hx : x % 1009 = 520) (hy : y % 1009 = 816) :
    (x:ℝ) ≠ y ∧ (y-x) % 1009 = 296 := by
  constructor
  · exact_mod_cast (show x ≠ y by omega)
  · omega


end GravityAction.Exchange
