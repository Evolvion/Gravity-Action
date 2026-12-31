import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import GravityAction.Momenta
import GravityAction.Sectional
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
Generic closed representatives and detection of multilinear curvature forms
by their symbols, for any number of slots larger than four. The four
designated legs are the determinant columns of Appendix A.
-/
noncomputable section
namespace GravityAction.Closure
open Finset Module Filter Topology Rotations Curvature Sectional Momenta
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Simultaneous avoidance of any finite collection of proper linear kernels. -/
theorem avoid (f : ι → E →ₗ[ℝ] ℝ) (hne : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  classical
  have aux (I : Finset ι) : ∃ x, ∀ i ∈ I, f i x ≠ 0 := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i I _ ih =>
      obtain ⟨x,hx⟩ := ih
      by_cases hn : f i x ≠ 0
      · exact ⟨x,by simpa using And.intro hn hx⟩
      obtain ⟨y,hy⟩ := hne i
      have hh : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ j ∈ I, f j x + t * f j y ≠ 0 := by
        apply (eventually_all_finset I).mpr
        intro j hj
        have hc : Continuous fun t : ℝ => f j x + t * f j y := by fun_prop
        exact (hc.continuousWithinAt (x := 0)).eventually
          (isOpen_ne.mem_nhds (by simpa using hx j hj))
      obtain ⟨t,ht,ht0⟩ := (hh.and self_mem_nhdsWithin).exists
      refine ⟨x+t • y, ?_⟩
      intro j hj
      rw [map_add,map_smul,smul_eq_mul]
      rcases mem_insert.mp hj with rfl|hj
      · rw [not_ne_iff.mp hn,zero_add]
        exact mul_ne_zero ht0 hy
      · exact ht j hj
  simpa using aux univ

theorem close {p : ι → Vec} (hp : Generic p) (hn : 4 < Fintype.card ι) :
    ∃ t : ι → ℝ, (∀ i, t i ≠ 0) ∧ ∑ i, t i • p i = 0 := by
  classical
  have hd : finrank ℝ Vec < Fintype.card ι := by simpa [Vec,Coord] using hn
  let f (i : ι) : Scales p →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (Scales p).subtype
  have he (i : ι) : ∃ t, f i t ≠ 0 := by
    obtain ⟨S,hi,_,hs⟩ := exists_subsuperset_card_eq
      (subset_univ ({i} : Finset ι))
      (show ({i} : Finset ι).card ≤ Fintype.card ι - finrank ℝ Vec by
        rw [card_singleton]; omega) (by rw [card_univ]; omega)
    obtain ⟨t, ht⟩ := (chart hp hd S hs).2 (fun _ => 1)
    have ht' : f i t = 1 := congrFun ht ⟨i,hi (mem_singleton_self i)⟩
    exact ⟨t,by rw [ht']; exact one_ne_zero⟩
  obtain ⟨t, ht⟩ := avoid f he
  exact ⟨t.val, ht, t.property⟩

/-- Replace simple squares by arbitrary curvatures, one slot at a time. -/
theorem extend (A : MultilinearMap ℝ (fun _ : ι => Riem) ℝ)
    (h : ∀ p u : ι → Vec, A (fun i => K (p i) (u i)) = 0) : A = 0 := by
  classical
  have aux (I : Finset ι) (x : ι → Riem) (hx : ∀ i ∉ I, ∃ p u, x i = K p u) : A x = 0 := by
    induction I using Finset.induction_on generalizing x with
    | empty =>
      choose p u he using fun i => hx i (notMem_empty _)
      rw [funext he]
      exact h p u
    | @insert i I _ ih =>
      have hz : A.toLinearMap x i = 0 := by
        apply determines
        intro p u
        rw [MultilinearMap.toLinearMap_apply]
        apply ih
        intro j hj
        by_cases hji : j = i
        · exact ⟨p,u,by simp [hji]⟩
        · simpa only [Function.update_of_ne hji] using hx j (by simp [hji,hj])
      have he := LinearMap.congr_fun hz (x i)
      rwa [MultilinearMap.toLinearMap_apply,Function.update_eq_self,LinearMap.zero_apply] at he
  exact MultilinearMap.ext fun x => aux univ x (by simp)

theorem K_scale {t : ℝ} (ht : t ≠ 0) (p u : Vec) : K (t • p) (t⁻¹ • u) = K p u := by
  have he : wedge (t • p) (t⁻¹ • u) = wedge p u := by
    funext j
    simp only [wedge,Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [K,K,he]

/-- Column minor of the four distinguished momenta (transpose convention). -/
def minor (b : Coord ↪ ι) (p : ι → Vec) : ℝ :=
  Matrix.det (Matrix.of fun i j : Coord => p (b i) j)

theorem nonzero_minor (b : Coord ↪ ι) {p : ι → Vec} (hp : Generic p)
    (hn : 4 < Fintype.card ι) {t : ι → ℝ} (ht : ∀ i, t i ≠ 0) :
    minor b (fun i => t i • p i) ≠ 0 := by
  classical
  let S := univ.map b
  have hs : S.card = 4 := by simp [S,Coord]
  have hi := hp S (by omega) (by simp [hs,Vec,Coord])
  let a : Coord → (S : Set ι) := fun j => ⟨b j,by simp [S]⟩
  have ha : Function.Injective a := fun _ _ h => b.injective (congrArg Subtype.val h)
  have he : LinearIndependent ℝ (fun i => p (b i)) := LinearIndependent.comp hi a ha
  have hw := he.units_smul (fun j => Units.mk0 _ (ht (b j)))
  unfold minor
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
  exact hw

/-- The determinant times the curvature form, restricted to closed
momenta, detects every continuous multilinear form, including the
six- and seven-forms used for uniqueness and closedness. -/
theorem detect (b : Coord ↪ ι) (hn : 4 < Fintype.card ι)
    (A : ContinuousMultilinearMap ℝ (fun _ : ι => Riem) ℝ)
    (h : ∀ p u : ι → Vec, ∑ i, p i = 0 →
      minor b p * A (fun i => K (p i) (u i)) = 0) : A = 0 := by
  suffices hh : A.toMultilinearMap = 0 by
    ext x
    exact MultilinearMap.congr_fun hh x
  apply extend
  intro p u
  let F (q : ι → Vec) := A (fun i => K (q i) (u i))
  have hc : Continuous F := by
    refine A.cont.comp (f := fun q : ι → Vec => fun i => K (q i) (u i)) ?_
    refine continuous_pi fun i => ?_
    have he : Continuous fun q : ι → Vec => (q i, u i) := by fun_prop
    exact continuous_K.comp he
  change F p = 0
  by_contra hp
  obtain ⟨q,hq,_,hg⟩ := generic_in {q | F q ≠ 0} (isOpen_ne_fun hc continuous_const) p hp
  obtain ⟨t,ht,he⟩ := close hg hn
  have hz := (mul_eq_zero.mp (h _ (fun i => (t i)⁻¹ • u i) he)).resolve_left
    (nonzero_minor b hg hn ht)
  apply hq
  simpa only [F,K_scale (ht _)] using hz

end GravityAction.Closure
