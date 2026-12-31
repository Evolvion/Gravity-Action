import GravityAction.Ward
import GravityAction.Mixed
import GravityAction.Action

/-!
The Killing-rank bound in Appendix C, after choosing k independent
Killing directions at a regular point. Only the k evaluations of each
covector are varied. Complementary components are parameters.
-/
noncomputable section
namespace GravityAction.Killing
open Ward Horizontal Action Polynomial

abbrev Columns (r k : ℕ) := Fin r → Fin k → ℝ

/-- The order on the fixed term is unrestricted because it is identically
zero. Terms with a derivative hitting the second slot are retained in full. -/
structure Experiment (r k W : ℕ) where
  H : Columns r k → Fin r → ℝ
  regular : ∀ i, Continuous fun p => H p i
  slice : Columns r k → Fin k → ℝ → Slice r
  killing : ∀ p d t, (slice p d t).fixed = 0
  orders : ∀ p d i, Top W (fun t => (slice p d t).hit i) (p i d * H p i)

variable {r k W : ℕ}

theorem Experiment.relation (e : Experiment r k W) (p : Columns r k) :
    ∑ i, e.H p i • p i = 0 := by
  funext d
  have hh := Top.balance (Below.zero (W := W)).top (e.orders p d) (fun t => by
    simpa [e.killing] using (e.slice p d t).full)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm,zero_add] using hh

theorem Experiment.zero (e : Experiment r k W) (h : r ≤ k) (p : Columns r k) : e.H p = 0 := by
  funext i
  by_contra hn
  obtain ⟨q,hq,hf⟩ := Mixed.full_in {q | e.H q i ≠ 0}
    (isOpen_ne_fun (e.regular i) continuous_const) p hn
  have hi := hf Finset.univ (by simpa)
  have he := Momenta.supported_zero hi (e.H q) (by simp) (e.relation q)
  exact hq (congrFun he i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → E →L[ℝ] ℝ}

def primitive (r : ℕ) (A : E → E →L[ℝ] ℝ) (x : E) := ((r:ℝ)+1)⁻¹ * A x x

theorem euler (h : Differentiable ℝ A) (hr : ∀ (t : ℝ) x, A (t • x) = t^r • A x)
    (x : E) : fderiv ℝ A x x = (r : ℝ) • A x := by
  have hx := (hasDerivAt_id' (𝕜 := ℝ) 1).smul_const x
  have he := HasFDerivAt.comp_hasDerivAt 1 (h (1 • x)).hasFDerivAt hx
  have ht := (hasDerivAt_pow r (1:ℝ)).smul_const (A x)
  simp only [Function.comp_def,hr,one_smul,one_pow,mul_one] at he ht
  exact he.unique ht

/-- Radial integration at every homogeneous degree, including zero. -/
theorem derivative (h : Differentiable ℝ A) (hr : ∀ (t : ℝ) x, A (t • x) = t^r • A x)
    (hc : ∀ x a b, exterior A x a b = 0) (x : E) :
    HasFDerivAt (primitive r A) (A x) x := by
  have hd := ((h x).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).const_smul
    (((r:ℝ)+1)⁻¹)
  apply hd.congr_fderiv
  ext a
  have he := sub_eq_zero.mp (hc x a x)
  simp only [smul_apply,add_apply,id_eq,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply,he,euler h hr,smul_eq_mul]
  have hn : (r:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

/-- A nonzero skew derivative would have a nonzero leading experiment
on some regular patch. This is the reduction by localization in Appendix C. -/
theorem action (rank : r ≤ k) (h : Differentiable ℝ A)
    (hr : ∀ (t : ℝ) x, A (t • x) = t^r • A x)
    (reduce : ∀ x a b, exterior A x a b ≠ 0 →
      ∃ W, ∃ e : Experiment r k W, ∃ p, e.H p ≠ 0) :
    ∀ x, HasFDerivAt (primitive r A) (A x) x := by
  apply derivative h hr
  intro x a b
  by_contra hn
  obtain ⟨_,e,p,hp⟩ := reduce _ _ _ hn
  exact hp (e.zero rank p)

end GravityAction.Killing
