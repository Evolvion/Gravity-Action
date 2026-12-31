import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
The two powers of a test momentum. Differentiate directly on the
closed-momentum subspace. This permits moving the dependent leg
at the same time as the vanishing leg.
-/
noncomputable section
namespace GravityAction.Transverse
open Filter Topology Finset
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A symmetric bilinear test-slot coefficient, differentiable in the
momenta. Only its restriction to tuples of total momentum zero is used. -/
structure Slot (j : ι) where
  B : V → V → (ι → V) → ℝ
  regular : ∀ x y, Differentiable ℝ (B x y)
  add : ∀ x y z p, B (x + y) z p = B x z p + B y z p
  scale : ∀ (t : ℝ) x y p, B (t • x) y p = t * B x y p
  symmetric : ∀ x y p, B x y p = B y x p
  gauge : ∀ p, (∑ i, p i) = 0 → ∀ y, B (p j) y p = 0

variable {j : ι} {p : ι → V}

omit [NormedSpace ℝ V] in
/-- One spare leg suffices to realize any value by a closed variation. -/
theorem lift (j k : ι) (h : j ≠ k) (v : V) :
    ∃ r : ι → V, (∑ i, r i) = 0 ∧ r j = v := by
  classical
  exact ⟨fun i => (if i = j then v else 0) - (if i = k then v else 0),
    by simp [sum_sub_distrib], by simp [h]⟩

theorem Slot.zero_on_line (S : Slot (V := V) j)
    (hp : ∑ i, p i = 0) (hj : p j = 0)
    (r : ι → V) (hr : ∑ i, r i = 0) (z : V) :
    (fun t : ℝ => S.B (r j) z (p + t • r)) = fun _ => 0 := by
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    ((S.regular _ _).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
  intro t ht
  have hc : ∑ i, (p + t • r) i = 0 := by
    simp [Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← Finset.smul_sum, hp, hr]
  have h := S.gauge _ hc z
  rw [Pi.add_apply, Pi.smul_apply, hj, zero_add, S.scale] at h
  exact (mul_eq_zero.mp h).resolve_left ht

theorem Slot.constant_zero (S : Slot (V := V) j)
    (hp : ∑ i, p i = 0) (hj : p j = 0) (k : ι) (hk : j ≠ k) (x y : V) :
    S.B x y p = 0 := by
  obtain ⟨r, hr, rfl⟩ := lift j k hk x
  simpa using congrFun (S.zero_on_line hp hj r hr y) 0

theorem Slot.diagonal (S : Slot (V := V) j)
    (hp : ∑ i, p i = 0) (hj : p j = 0)
    (r : ι → V) (hr : ∑ i, r i = 0) (z : V) :
    fderiv ℝ (S.B (r j) z) p r = 0 := by
  have d : HasDerivAt (fun t : ℝ => S.B (r j) z (p + t • r))
      (fderiv ℝ (S.B (r j) z) p r) 0 :=
    (S.regular _ _ p).hasFDerivAt.hasLineDerivAt r
  rw [S.zero_on_line hp hj r hr z] at d
  exact d.unique (hasDerivAt_const _ _)

theorem Slot.skew (S : Slot (V := V) j)
    (hp : ∑ i, p i = 0) (hj : p j = 0)
    (r u : ι → V) (hr : ∑ i, r i = 0) (hu : ∑ i, u i = 0) (z : V) :
    fderiv ℝ (S.B (r j) z) p u + fderiv ℝ (S.B (u j) z) p r = 0 := by
  have hf : S.B ((r+u) j) z = S.B (r j) z + S.B (u j) z :=
    funext fun _ => S.add _ _ _ _
  have h := S.diagonal hp hj (r+u) (by simp [sum_add_distrib, hr, hu]) z
  rw [hf, fderiv_add (S.regular _ _ p) (S.regular _ _ p),
    add_apply, map_add, map_add,
    S.diagonal hp hj r hr z, S.diagonal hp hj u hu z, zero_add, add_zero] at h
  exact h

theorem Slot.linear_zero (S : Slot (V := V) j)
    (hp : ∑ i, p i = 0) (hj : p j = 0) (k : ι) (hk : j ≠ k)
    (x y : V) (r : ι → V) (hr : ∑ i, r i = 0) :
    fderiv ℝ (S.B x y) p r = 0 := by
  obtain ⟨u, hu, rfl⟩ := lift j k hk x
  obtain ⟨v, hv, rfl⟩ := lift j k hk y
  have he (x y : V) : S.B x y = S.B y x := funext (S.symmetric x y)
  have a := S.skew hp hj u r hu hr (v j)
  have b := S.skew hp hj v u hv hu (r j)
  have c := S.skew hp hj r v hr hv (u j)
  rw [he (r j) (v j)] at a
  rw [he (u j) (r j)] at b
  rw [he (v j) (u j)] at c
  linear_combination (a - b + c) / 2

end GravityAction.Transverse
