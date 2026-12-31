import GravityAction.Pullback

/-!
Straight-line homotopy from an affine map to the identity.
For the origin it yields the primitive in Appendix A. For the affine
projection with fixed Ricci, it gives the factor used in Appendix B.
-/
noncomputable section
namespace GravityAction.Primitive
open Homotopy ContinuousAlternatingMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (a : V) (P : V →L[ℝ] V) (ω : V → Form V (n+1))

def path (z : ℝ × V) := a + P z.2 + z.1 • (z.2 - (a + P z.2))
def blend (t : ℝ) (v : V) := P v + t • (v - P v)
def beta (x : V) := primitive (Pullback.form ω (path a P)) x

theorem regular : ContDiff ℝ 2 (path a P) := by
  unfold path
  fun_prop

theorem velocity (t : ℝ) (x v : V) (s : ℝ) :
    fderiv ℝ (path a P) (t,x) (s,v) = blend P t v + s • (x - (a + P x)) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := (t,x))
  have hx := hasFDerivAt_snd (𝕜 := ℝ) (p := (t,x))
  have hp := (P.hasFDerivAt.comp (t,x) hx).const_add a
  have hh := hp.add (ht.smul (hx.sub hp))
  have he : fderiv ℝ (path a P) (t,x) = _ := hh.fderiv
  rw [he]
  simp [blend,ContinuousLinearMap.smulRight_apply,add_assoc]

variable [FiniteDimensional ℝ V]

theorem formula (h : ContDiff ℝ 1 ω) (hc : ∀ x, extDeriv ω x = 0) (x : V) :
    extDeriv (beta a P ω) x = ω x - (ω (a + P x)).compContinuousLinearMap P := by
  have hh := Homotopy.formula (Pullback.regular h (regular a P))
    (Pullback.closed h (regular a P) hc) x
  unfold beta
  rw [hh]
  have h₁ : horizontal (Pullback.form ω (path a P) (1,x)) = ω x := by
    ext v
    change ω (path a P (1,x)) (fun i => fderiv ℝ (path a P) (1,x) (0,v i)) = ω x v
    simp [velocity,blend,path]
  have h₀ : horizontal (Pullback.form ω (path a P) (0,x)) =
      (ω (a + P x)).compContinuousLinearMap P := by
    ext v
    change ω (path a P (0,x)) (fun i => fderiv ℝ (path a P) (0,x) (0,v i)) =
      ω (a + P x) (fun i => P (v i))
    simp [velocity,blend,path]
  rw [h₁,h₀]

/-- The integrand in the first slot is the displacement from the affine
slice. The other slots are carried by the differential of the homotopy. -/
theorem value (h : ContDiff ℝ 1 ω) (x : V) (v : Fin n → V) :
    beta a P ω x v =
      ∫ t : ℝ in 0..1, ω (path a P (t,x)) (Fin.cons (x - (a + P x)) (blend P t ∘ v)) := by
  let F (t : ℝ) : Form V n := contract (Pullback.form ω (path a P) (t,x))
  have hf : Continuous F := contract.continuous.comp
    ((Pullback.regular h (regular a P)).continuous.comp (continuous_id.prodMk continuous_const))
  let L : Form V n →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ V ℝ v
  have he (t : ℝ) : L (F t) =
      ω (path a P (t,x)) (Fin.cons (x - (a + P x)) (blend P t ∘ v)) := by
    change ω (path a P (t,x)) (fderiv ℝ (path a P) (t,x) ∘
      (Fin.cons time (insert ∘ v) : Fin (n+1) → ℝ × V)) = _
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp [time,velocity,blend]
    | succ i =>
      change fderiv ℝ (path a P) (t,x) (0,v i) = blend P t (v i)
      simp [velocity]
  change L (∫ t : ℝ in 0..1, F t) = _
  rw [← L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
  simp only [he]

theorem fixed (h : ContDiff ℝ 1 ω) (x : V) (hx : a + P x = x) :
    beta a P ω x = 0 := by
  ext v
  rw [value a P ω h,hx,sub_self]
  have hz (t : ℝ) : ω (path a P (t,x)) (Fin.cons 0 (blend P t ∘ v)) = 0 := by
    change (ω (path a P (t,x))).curryLeft 0 (blend P t ∘ v) = 0
    rw [_root_.map_zero]
    rfl
  simp [hz]

theorem radial (h : ContDiff ℝ 1 ω) (hc : ∀ x, extDeriv ω x = 0) :
    extDeriv (beta 0 0 ω) = ω := by
  funext x
  rw [formula _ _ _ h hc,show (ω ((0:V) + (0 : V →L[ℝ] V) x)).compContinuousLinearMap
    (0 : V →L[ℝ] V) = 0 from ?_,sub_zero]
  ext v
  exact (ω _).map_coord_zero (i := 0) (by simp)

theorem projection (h : ContDiff ℝ 1 ω) (hc : ∀ x, extDeriv ω x = 0)
    (restrict : ∀ x, (ω (a + P x)).compContinuousLinearMap P = 0) :
    extDeriv (beta a P ω) = ω ∧ ∀ x, a + P x = x → beta a P ω x = 0 := by
  refine ⟨?_,fixed a P ω h⟩
  funext x
  rw [formula a P ω h hc,restrict,sub_zero]


end GravityAction.Primitive
