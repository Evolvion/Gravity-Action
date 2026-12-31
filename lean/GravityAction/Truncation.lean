import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
Taylor truncation for smooth maps of two real normed jet spaces.
The conclusion is an exact weighted polynomial evaluated on the jets,
with no analyticity assumption or convergent infinite series.
-/
noncomputable section
namespace GravityAction.Truncation
open scoped ContDiff
open Finset Set

variable {U V E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull the derivatives back to the line from zero to x. -/
theorem line {f : V → E} (hf : ContDiff ℝ ∞ f) (x : V)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    iteratedDerivWithin k (fun s : ℝ => f (s • x)) (Icc 0 1) t =
      iteratedFDeriv ℝ k f (t • x) (fun _ => x) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ x
  have hh : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
  change iteratedDerivWithin k (f ∘ L) (Icc 0 1) t = _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (hh.contDiffAt.of_le (by simp)) ht,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hf t (by simp),ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L]

theorem finite {f : V → E} (hf : ContDiff ℝ ∞ f) {N : ℕ} (hN : 0 < N)
    (hz : ∀ y, iteratedFDeriv ℝ N f y = 0) (x : V) :
    f x = ∑ k ∈ range N, (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 (fun _ => x) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let g (t : ℝ) := f (t • x)
  have hg : ContDiff ℝ ∞ g :=
    hf.comp (ContinuousLinearMap.toSpanSingleton ℝ x).contDiff
  have hn := taylor_mean_remainder_bound (n := n) (C := 0)
    (f := g) (zero_le_one : (0:ℝ) ≤ 1) (hg.of_le (by simp)).contDiffOn
    (right_mem_Icc.mpr zero_le_one) (by
      intro t ht
      rw [line hf x _ ht,hz]
      simp)
  have he : g 1 = taylorWithinEval g n (Icc 0 1) 0 1 := by
    simpa [sub_eq_zero] using hn
  rw [show f x = g 1 by simp [g],he,taylor_within_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [line hf x k (left_mem_Icc.mpr zero_le_one)]
  simp

def order (D m : ℕ) := 2 * (D - m) - 1

abbrev Block (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin m => V) E

def part (F : U → V → E) (m : ℕ) (u : U) : Block V E m :=
  iteratedFDeriv ℝ m (F u) 0

def Cut (F : U → V → E) (D m : ℕ) : Prop :=
  ∀ u, iteratedFDeriv ℝ (order D m) (part F m) u = 0

def expansion (F : U → V → E) (D : ℕ) (u : U) (v : V) : E :=
  ∑ m ∈ range D, (m.factorial : ℝ)⁻¹ •
    ∑ k ∈ range (order D m), (k.factorial : ℝ)⁻¹ •
      (iteratedFDeriv ℝ k (part F m) 0 (fun _ => u)) (fun _ => v)

/-- All and only the pairs admitted by the weight bound are retained. -/
theorem admissible {D m k : ℕ} (h : 0 < D) :
    m ∈ range D ∧ k ∈ range (order D m) ↔ k + 2*m ≤ 2*(D-1) := by
  simp only [Finset.mem_range,order]
  omega

/-- Descend in the number of fourth derivatives. The hypothesis at level
m may use the conclusion at m+1, the strict gap in the proof of Lemma 4. -/
theorem descend {F : U → V → E} {D : ℕ}
    (step : ∀ m < D, (m+1 < D → Cut F D (m+1)) → Cut F D m) (m : ℕ) (hm : m < D) :
    Cut F D m := by
  apply step m hm
  intro hn
  exact descend step (m+1) hn
termination_by D-m

theorem graded {F : U → V → E} {D : ℕ} (hD : 0 < D)
    (smooth : ∀ u, ContDiff ℝ ∞ (F u)) (regular : ∀ m < D, ContDiff ℝ ∞ (part F m))
    (top : ∀ u v, iteratedFDeriv ℝ D (F u) v = 0)
    (step : ∀ m < D, (m+1 < D → Cut F D (m+1)) → Cut F D m)
    (u : U) (v : V) : F u v = expansion F D u v := by
  rw [finite (smooth u) hD (top u),expansion]
  refine sum_congr rfl fun m hm => ?_
  have h := Finset.mem_range.mp hm
  have hp : 0 < order D m := by unfold order; omega
  change _ • (part F m u) _ = _
  rw [finite (regular m h) hp (descend step m h)]
  simp

end GravityAction.Truncation
