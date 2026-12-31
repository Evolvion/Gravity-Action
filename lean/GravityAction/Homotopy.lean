import GravityAction.Variation

/-!
The homotopy operator on a cylinder. Integrate the time contraction
and take the exterior derivative on the base, with the time argument
placed first. This fixes the sign used for both curvature primitives.
-/
noncomputable section
namespace GravityAction.Homotopy
open ContinuousAlternatingMap Variation

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {B : ℝ × E → Form (ℝ × E) (n+1)}

def insert : E →L[ℝ] (ℝ × E) := ContinuousLinearMap.inr ℝ ℝ E
def time : ℝ × E := (1,0)

def horizontal : Form (ℝ × E) n →L[ℝ] Form E n := compContinuousLinearMapCLM insert

def contract : Form (ℝ × E) (n+1) →L[ℝ] Form E n :=
  horizontal.comp (curryLeftLI.toContinuousLinearMap.flip time)

theorem contract_apply (f : Form (ℝ × E) (n+1)) (v : Fin n → E) :
    contract f v = f (Fin.cons time (insert ∘ v)) := rfl

theorem remove (i : Fin (n+1)) (v : Fin (n+1) → E) :
    i.succ.removeNth (α := fun _ => ℝ × E) (Fin.cons time (insert ∘ v)) =
      (Fin.cons time (insert ∘ i.removeNth v) : Fin (n+1) → ℝ × E) :=
  Fin.cons_comp_succ_succAbove time (insert ∘ v) i

/-- The time component of the exterior derivative. -/
theorem pointwise (h : ContDiff ℝ 1 B) (z : ℝ × E) :
    alternatizeUncurryFin (partialX (contract ∘ B) z) + contract (extDeriv B z) =
      horizontal (fderiv ℝ B z time) := by
  have hd := (h.differentiable one_ne_zero z).hasFDerivAt
  have hc := (contract.hasFDerivAt.comp z hd).fderiv
  ext v
  rw [ContinuousAlternatingMap.add_apply,contract_apply,extDeriv,
    alternatizeUncurryFin_apply,alternatizeUncurryFin_apply,Fin.sum_univ_succ (n := n+1)]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.cons_zero,Fin.removeNth_zero,
    Fin.tail_cons,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Fin.cons_succ,remove,
    Function.comp_apply,Finset.sum_neg_distrib,partialX,hc,
    ContinuousLinearMap.comp_apply,contract_apply]
  change _ + (_ + -_) = fderiv ℝ B z time (insert ∘ v)
  simp only [insert]
  rw [add_left_comm, add_neg_cancel, add_zero]

def primitive (B : ℝ × E → Form (ℝ × E) (n+1)) (x : E) : Form E n :=
  ∫ t : ℝ in 0..1, contract (B (t,x))

theorem time_derivative (h : ContDiff ℝ 1 B) (x : E) (t : ℝ) :
    HasDerivAt (fun s => horizontal (B (s,x)))
      (horizontal (fderiv ℝ B (t,x) time)) t := by
  have ht : HasDerivAt (fun s : ℝ => (s,x)) time t := by
    have hh := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t (𝕜 := ℝ))
    exact hh.hasDerivAt
  have hd := (h.differentiable one_ne_zero (t,x)).hasFDerivAt
  have hh := HasFDerivAt.comp_hasDerivAt (l := horizontal ∘ B) (f := fun s : ℝ => (s,x)) t
    (horizontal.hasFDerivAt.comp (t,x) hd) ht
  exact hh

theorem regular [FiniteDimensional ℝ E] (h : ContDiff ℝ 1 B) : ContDiff ℝ 1 (primitive B) :=
  Variation.regular (f := contract ∘ B) (contract.contDiff.comp h)

/-- Integrating one coordinate gives the boundary term minus the
integral of the exterior derivative. -/
theorem cylinder [FiniteDimensional ℝ E] (h : ContDiff ℝ 1 B) (x : E) :
    extDeriv (primitive B) x + primitive (extDeriv B) x =
      horizontal (B (1,x)) - horizontal (B (0,x)) := by
  have hf : ContDiff ℝ 1 (contract ∘ B) := contract.contDiff.comp h
  have hi := integrate hf x
  have hk : Continuous (fun t : ℝ => partialX (contract ∘ B) (t,x)) :=
    (cont hf).comp (continuous_id.prodMk continuous_const)
  let A := alternatizeUncurryFinCLM ℝ E ℝ (n := n)
  have he (t : ℝ) : A (partialX (contract ∘ B) (t,x)) + contract (extDeriv B (t,x)) =
      horizontal (fderiv ℝ B (t,x) time) := pointwise h _
  have hx : Continuous (fun t : ℝ => contract (extDeriv B (t,x))) := by
    let L := alternatizeUncurryFinCLM ℝ (ℝ × E) ℝ (n := n+1)
    exact contract.continuous.comp (L.continuous.comp
      ((h.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)))
  change A (fderiv ℝ (fun y => ∫ t : ℝ in 0..1, (contract ∘ B) (t,y)) x) +
    (∫ t : ℝ in 0..1, contract (extDeriv B (t,x))) = _
  have ha : Continuous (fun t : ℝ => A (partialX (contract ∘ B) (t,x))) := A.continuous.comp hk
  rw [hi.fderiv,← A.intervalIntegral_comp_comm (hk.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hx.intervalIntegrable _ _)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (time_derivative h x t).congr_deriv (he t).symm)
    ((ha.add hx).intervalIntegrable _ _)

/-- A closed form on the cylinder gives a primitive of the endpoint
difference on the base, by actual integration of its time contraction. -/
theorem formula [FiniteDimensional ℝ E] (h : ContDiff ℝ 1 B) (hc : ∀ z, extDeriv B z = 0)
    (x : E) : extDeriv (primitive B) x = horizontal (B (1,x)) - horizontal (B (0,x)) := by
  simpa [primitive,hc] using cylinder h x


end GravityAction.Homotopy
