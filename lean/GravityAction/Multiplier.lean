import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Formal multipliers in Appendices B and F. The coefficients of the
operator may be noncommuting endomorphisms of the space of densities.
Only a finite convolution is used at any one order.
-/
noncomputable section
namespace GravityAction.Multiplier
open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def applySeries (K : ℕ → V →ₗ[ℝ] V) (E : ℕ → V) (n : ℕ) :=
  ∑ j ∈ range (n+1), K j (E (n-j))

variable {K : ℕ → V →ₗ[ℝ] V} {E : ℕ → V} {D n : ℕ}

/-- A term at order n can only split into orders adding to n. -/
theorem first (hK : ∀ i < D, K i = 0) (h : n < D) : applySeries K E n = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [hK i (by have := mem_range.mp hi; omega)]
  rfl

theorem leading (hK : ∀ i < D, K i = 0) (hE : E 0 = 0) (h : n ≤ D+1) :
    applySeries K E n = if n = D+1 then K D (E 1) else 0 := by
  by_cases hn : n < D
  · rw [first hK hn,ite_eq_right (by omega)]
  unfold applySeries
  rw [sum_eq_single_of_mem D (mem_range.mpr (by omega))]
  · by_cases he : n = D+1
    · simp [he]
    · have : n = D := by omega
      simp [this,hE]
  · intro j hj hjd
    by_cases hj' : j < D
    · rw [hK j hj']; rfl
    · rw [show n-j = 0 by omega,hE,map_zero]

/-- At the first possible failure, the multiplier changes only the
coefficient D+1, by the operator of degree D on the linearized equation. -/
theorem remove (hK : ∀ i < D, K i = 0) (hE : E 0 = 0) (h : n ≤ D+1)
    (F : ℕ → V) (hs : ∀ i ≤ D+1, E i = F i + if i = D+1 then K D (E 1) else 0) :
    (E - applySeries K E) n = F n := by
  rw [Pi.sub_apply,leading hK hE h,hs n h,add_sub_cancel_right]

/-- Both compositions are the identity below twice the initial degree.
This includes D+1 for D greater than two. -/
theorem inverse (hK : ∀ i < D, K i = 0) (h : n < 2*D) (E : ℕ → V) :
    let plus := fun A => A + applySeries K A
    let minus := fun A => A - applySeries K A
    plus (minus E) n = E n ∧ minus (plus E) n = E n := by
  have hh (i : ℕ) (hi : i ∈ range (n+1)) :
      K i (applySeries K E (n-i)) = 0 := by
    by_cases he : i < D
    · rw [hK i he]; rfl
    · rw [first hK (by omega),map_zero]
  have hz : applySeries K (applySeries K E) n = 0 := sum_eq_zero hh
  simp only [Pi.add_apply, Pi.sub_apply, applySeries, map_add, map_sub, sum_add_distrib,
    sum_sub_distrib] at hz ⊢
  rw [hz]
  simp

/-- Scalar trace factor at fixed dimension, before taking Taylor coefficients. -/
theorem trace {D : ℕ} (h : 2 < D) (R Λ : ℝ) :
    R - 2*D*Λ / ((D:ℝ)-2) =
      -2 / ((D:ℝ)-2) * (R - D*R/2 + D*Λ) := by
  have hh : (D:ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  field_simp
  ring

end GravityAction.Multiplier
