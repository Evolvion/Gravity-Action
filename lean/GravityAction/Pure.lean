import GravityAction.Jets
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Vector
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.MvPolynomial.Funext

/-!
Symmetric derivative slots in multi-index coordinates. Independence of
distinct real monomials implies that the directions A ⊗ pᵏ span the
entire jet block, including for k = 3 and k = 4.
-/
noncomputable section
namespace GravityAction.Pure
open Finset Submodule MvPolynomial Jets
variable {δ α : Type*} [DecidableEq δ] [Fintype δ] [DecidableEq α] [Fintype α] {k : ℕ}

abbrev SymJet (α δ : Type*) (k : ℕ) := (α × Sym δ k) → ℝ

def index (s : Sym δ k) := Multiset.toFinsupp s.toMultiset

omit [Fintype δ] in
theorem distinct : Function.Injective (index (δ := δ) (k := k)) :=
  fun _ _ he => Sym.ext (Multiset.toFinsupp.injective he)

def pure (k : ℕ) (A : α → ℝ) (p : δ → ℝ) : SymJet α δ k :=
  fun j => A j.1 * (index j.2).prod (fun i n => p i ^ n)

theorem coordinates (F : SymJet α δ k →ₗ[ℝ] ℝ) (T : SymJet α δ k) :
    F T = ∑ i, T i * F (Pi.single i 1) := by
  have he : T = ∑ i, T i • (Pi.single i 1 : SymJet α δ k) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = F (∑ i, T i • (Pi.single i 1 : SymJet α δ k)) := congrArg F he
    _ = _ := by simp [map_sum]

/-- Every linear functional annihilating the pure tensors is zero. -/
theorem annihilator (F : SymJet α δ k →ₗ[ℝ] ℝ)
    (h : ∀ A p, F (pure k A p) = 0) : F = 0 := by
  have hz (a : α) (s : Sym δ k) : F (Pi.single (a,s) 1) = 0 := by
    let P : MvPolynomial δ ℝ :=
      ∑ t : Sym δ k, monomial (index t) (F (Pi.single (a,t) 1))
    have he : P = 0 := by
      apply MvPolynomial.funext
      intro p
      have hh := h (Pi.single a 1) p
      rw [coordinates,Fintype.sum_prod_type] at hh
      simpa [P,pure,Pi.single_apply,eval_monomial,mul_comm] using hh
    have hc := congrArg (fun φ : MvPolynomial δ ℝ => φ.coeff (index s)) he
    simpa [P,coeff_sum,coeff_monomial,distinct.eq_iff] using hc
  apply LinearMap.ext
  intro T
  rw [coordinates]
  exact sum_eq_zero fun ⟨a,s⟩ _ => by rw [hz,mul_zero]

def directions (α δ : Type*) [DecidableEq δ] [Fintype δ] [DecidableEq α] [Fintype α]
    (k : ℕ) : Directions (α → ℝ) (δ → ℝ) (SymJet α δ k) where
  pure := pure k
  generates := by
    by_contra hn
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    exact hf (annihilator f fun A p => hk (subset_span ⟨(A,p),rfl⟩))

open scoped ContDiff
abbrev MatrixField (δ : Type*) := δ → δ → ℝ

/-- Component evaluation on a pair of arbitrary covectors. -/
def output (δ : Type*) [Fintype δ] [DecidableEq δ] : Output (δ → ℝ) (MatrixField δ) where
  eval := {
    toFun T := {
      toFun x := {
        toFun y := ∑ i, ∑ j, T i j * x i * y j
        map_add' y z := by simp [mul_add,sum_add_distrib]
        map_smul' t y := by simp [mul_left_comm,mul_sum]
      }
      map_add' x y := by ext z; simp [mul_add,add_mul,sum_add_distrib]
      map_smul' t x := by ext z; simp [mul_left_comm,mul_assoc,mul_sum]
    }
    map_add' T U := by ext x y; simp [add_mul,sum_add_distrib]
    map_smul' t T := by ext x y; simp [mul_assoc,mul_sum]
  }
  faithful := by
    intro T h
    funext i j
    have hh := LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single i 1)) (Pi.single j 1)
    simpa [Pi.single_apply] using hh

abbrev Jet (D k : ℕ) := SymJet (Sym (Fin D) 2) (Fin D) k

/-- Four- and three-jet coordinates of a symmetric metric, with lower jets
fixed as parameters. Only the differentiated divergence identities and
smoothness of the partial derivatives enter as inputs. -/
theorem density {D : ℕ} (dim : D = 3 ∨ D = 4)
    (F : Jet D 3 → Jet D 4 → MatrixField (Fin D))
    (hf : ∀ u, ContDiff ℝ ∞ (F u))
    (hr : ∀ m < D, ContDiff ℝ ∞ (Truncation.part F m))
    (hp : Principal F D (directions _ _ 4) (output _))
    (hm : Rows F D (directions _ _ 3) (directions _ _ 4) (output _))
    (u : Jet D 3) (v : Jet D 4) : F u v = Truncation.expansion F D u v :=
  polynomial (by simp) dim hf hr hp hm u v

end GravityAction.Pure
