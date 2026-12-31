import GravityAction.Fourth
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
Extract Section 6 directly from an undivided polynomial of total degree
sixteen. No equation on individual coefficients or a divided symbol is
postulated. All five covectors are fixed throughout the calculation.
-/
noncomputable section
namespace GravityAction.Coefficients
open MvPolynomial Finset Fourth

abbrev D := Fin 5 →₀ ℕ
abbrev Poly := MvPolynomial (Fin 5) ℝ

def index (i j k l m : ℕ) : D :=
  Finsupp.equivFunOnFinite.symm ![i+2,j+2,k+2,l+2,m+2]

/-- At top degree the six units of weight must all have been spent.
Every input therefore supplies at least two derivatives. -/
theorem saturated (d : D) (degree : ∑ i, d i = 16) (weight : ∑ i, (d i - 2) ≤ 6) :
    ∀ i, 2 ≤ d i := by
  intro i
  by_contra hn
  have he : (∑ j, d j) < ∑ j, (d j - 2 + 2) := by
    exact sum_lt_sum (fun j _ => by omega) ⟨i,mem_univ i,by omega⟩
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  omega

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Raw (x y z c e : V) where
  Y : V →ₗ[ℝ] V →ₗ[ℝ] Poly
  sym : ∀ v w, Y v w = Y w v
  total : ∀ v w d, d ∈ (Y v w).support → ∑ i, d i = 16
  budget : ∀ v w d, d ∈ (Y v w).support → ∑ i, (d i - 2) ≤ 6
  order : ∀ v w i, degreeOf i (Y v w) ≤ 4
  transverse : ∀ w (t : Fin 5 → ℝ),
    eval t (Y w (t 0 • x + t 1 • y + t 2 • z + t 3 • c + t 4 • e)) = 0

variable {x y z c e : V} (R : Raw x y z c e)

theorem Raw.identity (w : V) :
    X 0 * R.Y w x + X 1 * R.Y w y + X 2 * R.Y w z +
    X 3 * R.Y w c + X 4 * R.Y w e = 0 := by
  apply MvPolynomial.funext
  intro t
  simpa [map_add,map_smul,smul_eq_C_mul] using R.transverse w t

theorem Raw.range (v w : V) (d : D) (a : Fin 5) (h : (R.Y v w).coeff d ≠ 0) :
    2 ≤ d a ∧ d a ≤ 4 := by
  have hm := mem_support_iff.mpr h
  exact ⟨saturated d (R.total _ _ d hm) (R.budget _ _ d hm) a,
    (monomial_le_degreeOf a hm).trans (R.order _ _ _)⟩

def Raw.term (i j k l m : ℕ) : Form V :=
  { toFun := fun w => (lcoeff ℝ (index i j k l m)).comp (R.Y w)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

theorem Raw.shift (w v : V) (a : Fin 5) (d d' : D) (n : ℕ)
    (h : d a = n+2) (he : n ≠ 0 → d - Finsupp.single a 1 = d') :
    (X a * R.Y w v).coeff d =
      if n = 0 then 0 else (R.Y w v).coeff d' := by
  rw [coeff_X_mul',ite_eq_left (Finsupp.mem_support_iff.mpr (by omega))]
  split
  · rename_i hn
    by_contra hh
    have le := (R.range w v _ a hh).1
    simp [Finsupp.tsub_apply,h,hn] at le
  · rename_i hn
    rw [he hn]

theorem Raw.bound (i j k l m : ℕ)
    (h : 2 < i ∨ 2 < j ∨ 2 < k ∨ 2 < l ∨ 2 < m) : R.term i j k l m = 0 := by
  ext w v
  change (R.Y w v).coeff (index i j k l m) = 0
  by_contra hn
  have hh (a) := (R.range w v _ a hn).2
  have h₀ : i+2 ≤ 4 := hh 0
  have h₁ : j+2 ≤ 4 := hh 1
  have h₂ : k+2 ≤ 4 := hh 2
  have h₃ : l+2 ≤ 4 := hh 3
  have h₄ : m+2 ≤ 4 := hh 4
  omega

/-- The five-variable coefficient system follows from the original
undivided divergence law on real covectors. -/
def Raw.symbol : Fourth.Symbol x y z c e where
  coeff := R.term
  symm := by
    intro i j k l m w v
    exact congrArg (fun P : Poly => P.coeff (index i j k l m)) (R.sym w v)
  bound := R.bound
  law := by
    intro i j k l m w
    have hh := congrArg (fun P : Poly => P.coeff (index i j k l m)) (R.identity w)
    simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_zero,Finsupp.add_apply,Finsupp.zero_apply] at hh
    rw [
      R.shift w x 0 (index i j k l m) (index (i-1) j k l m) i rfl (by
        intro hn
        ext t
        fin_cases t <;> simp [index,Finsupp.tsub_apply]
        omega),
      R.shift w y 1 (index i j k l m) (index i (j-1) k l m) j rfl (by
        intro hn
        ext t
        fin_cases t <;> simp [index,Finsupp.tsub_apply]
        omega),
      R.shift w z 2 (index i j k l m) (index i j (k-1) l m) k rfl (by
        intro hn
        ext t
        fin_cases t <;> simp [index,Finsupp.tsub_apply]
        omega),
      R.shift w c 3 (index i j k l m) (index i j k (l-1) m) l rfl (by
        intro hn
        ext t
        fin_cases t <;> simp [index,Finsupp.tsub_apply]
        omega),
      R.shift w e 4 (index i j k l m) (index i j k l (m-1)) m rfl (by
        intro hn
        ext t
        fin_cases t <;> simp [index,Finsupp.tsub_apply]
        omega)] at hh
    exact hh
/-- The only possible background coefficient vanishes at the chosen tuple. -/
theorem Raw.placement {a : ℝ} (hc : c = a • x - y - z)
    {w : V} (hw : w ∈ Submodule.span ℝ {x,y,z}) :
    (R.Y w w).coeff (index 2 1 1 1 1) = 0 :=
  R.symbol.restriction_zero hc hw

end GravityAction.Coefficients
