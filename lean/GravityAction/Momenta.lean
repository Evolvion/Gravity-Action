import GravityAction.Degrees
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
Choose generic momenta without leaving the momentum-conservation subspace.
Then derive the dimension and all coordinate charts of the scale kernel.
-/
noncomputable section
namespace GravityAction.Momenta
open Finset Submodule Module Filter Topology
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]

/-- Every proper list of at most D legs is independent. The qualifier
"proper" matters before the lower bound on the number of legs is known. -/
def Generic (q : ι → V) : Prop :=
  ∀ S : Finset ι, S.card < Fintype.card ι → S.card ≤ finrank ℝ V →
    LinearIndepOn ℝ q (S : Set ι)

/-- Perturb on a chosen set of legs, using a spare leg to keep the sum fixed. -/
theorem perturb (U : Set (ι → V)) (ho : IsOpen U) (q₀ : ι → V) (hu : q₀ ∈ U)
    (S : Finset ι) (hproper : S.card < Fintype.card ι) (hd : S.card ≤ finrank ℝ V) :
    ∃ q ∈ U, (∑ i, q i) = (∑ i, q₀ i) ∧ LinearIndepOn ℝ q (S : Set ι) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨q₀, hu, rfl, by simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at hd
    obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert i T).card < (univ : Finset ι).card by simpa using hproper)
    rw [card_insert_of_notMem hi] at hproper
    simp only [mem_insert, not_or] at hj
    obtain ⟨q, hq, he, hl⟩ := ih (by omega) (by omega)
    rw [coe_insert]
    let B := span ℝ (q '' (T : Set ι))
    by_cases h : q i ∈ B
    · have hsmall : finrank ℝ B < finrank ℝ V := by
        have hle := finrank_span_finset_le_card (R := ℝ) (T.image q)
        rw [coe_image] at hle
        exact lt_of_le_of_lt (hle.trans card_image_le) hd
      obtain ⟨v, hv⟩ := B.exists_of_finrank_lt hsmall
      let d : ι → V := fun a => (if a = i then v else 0) - (if a = j then v else 0)
      let b (t : ℝ) := q + t • d
      have ht : Tendsto b (𝓝[≠] (0 : ℝ)) (𝓝 q) := by
        have hc : Continuous b := continuous_const.add (continuous_id.smul continuous_const)
        simpa [b] using (hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
      obtain ⟨t, htu, ht0⟩ := ((ht.eventually (ho.mem_nhds hq)).and self_mem_nhdsWithin).exists
      have eq : Set.EqOn q (b t) (T : Set ι) := by
        intro a ha
        have ai : a ≠ i := fun e => hi (e ▸ ha)
        have aj : a ≠ j := fun e => hj.2 (e ▸ ha)
        simp [b, d, ai, aj]
      refine ⟨b t, htu, ?_, (hl.congr eq).insert ?_⟩
      · have hd0 : ∑ a, d a = 0 := by simp [d, sum_sub_distrib]
        simp only [b, Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← Finset.smul_sum,
          hd0, smul_zero, add_zero, he]
      · rw [← eq.image_eq]
        have hbt : b t i = q i + t • v := by simp [b, d, Ne.symm hj.1]
        rw [hbt]
        exact fun hh => hv t ht0 (by simpa using B.sub_mem hh h)
    · exact ⟨q, hq, he, hl.insert h⟩


/-- Meet finitely many rank conditions and preserve an arbitrary open test,
for example the nonvanishing of a chosen symbol component. -/
theorem generic_in (U : Set (ι → V)) (ho : IsOpen U) (q₀ : ι → V) (hu : q₀ ∈ U) :
    ∃ q ∈ U, (∑ i, q i) = (∑ i, q₀ i) ∧ Generic q := by
  classical
  have aux (J : Finset (Finset ι)) :
      ∃ q ∈ U, (∑ i, q i) = (∑ i, q₀ i) ∧
        ∀ S ∈ J, S.card < Fintype.card ι → S.card ≤ finrank ℝ V →
          LinearIndepOn ℝ q (S : Set ι) := by
    induction J using Finset.induction_on generalizing U q₀ with
    | empty => exact ⟨q₀, hu, rfl, by simp⟩
    | @insert S J _ ih =>
      by_cases good : S.card < Fintype.card ι ∧ S.card ≤ finrank ℝ V
      · obtain ⟨p, hp, he, hl⟩ := perturb U ho q₀ hu S good.1 good.2
        let O : Set (ι → V) := {q | LinearIndepOn ℝ q (S : Set ι)}
        have oo : IsOpen O := by
          let r : (ι → V) → S → V := fun q i => q i
          have hr : Continuous r := continuous_pi fun i => continuous_apply i.val
          exact isOpen_setOfPred_linearIndependent.preimage hr
        obtain ⟨q, hq, eq, hh⟩ := ih (U ∩ O) (ho.inter oo) p ⟨hp,hl⟩
        refine ⟨q, hq.1, eq.trans he, fun T hT => ?_⟩
        rcases mem_insert.mp hT with rfl | hm
        · exact fun _ _ => hq.2
        · exact hh _ hm
      · obtain ⟨q, hq, eq, hh⟩ := ih U ho q₀ hu
        refine ⟨q, hq, eq, fun T hT => ?_⟩
        rcases mem_insert.mp hT with rfl | hm
        · exact fun ha hb => False.elim (good ⟨ha,hb⟩)
        · exact hh _ hm
  obtain ⟨q, hq, he, h⟩ := aux univ
  exact ⟨q, hq, he, fun S => h S (mem_univ _)⟩



omit [FiniteDimensional ℝ V] in
/-- Independence on a subset forbids a relation supported on that subset. -/
theorem supported_zero {q : ι → V} {S : Finset ι}
    (hi : LinearIndepOn ℝ q (S : Set ι)) (x : ι → ℝ)
    (hx : ∀ i, i ∉ S → x i = 0)
    (hz : ∑ i, x i • q i = 0) : x = 0 := by
  classical
  have he : ∑ i : S, x i • q i = 0 := by
    rw [← sum_subtype S (fun _ => Iff.rfl) (fun i => x i • q i)]
    refine Eq.trans (sum_subset (subset_univ S) ?_) hz
    exact fun i _ h => by rw [hx i h, zero_smul]
  funext i
  by_cases h : i ∈ S
  · exact Fintype.linearIndependent_iff.mp hi (fun j => x j) he ⟨i,h⟩
  · exact hx i h

omit [FiniteDimensional ℝ V] in
/-- The anchor coefficient vanishes, and at least one other coefficient
is nonzero. The momentum relation then needs at least D+2 legs. -/
theorem arity {q : ι → V} (hq : Generic q) (a : ι) (H : ι → ℝ)
    (ha : H a = 0) (hnz : H ≠ 0) (hrel : ∑ i, H i • q i = 0) :
    finrank ℝ V + 2 ≤ Fintype.card ι := by
  classical
  by_contra! h
  have hc : (univ.erase a).card + 1 = Fintype.card ι := by
    rw [card_erase_add_one (mem_univ _), card_univ]
  apply hnz
  apply supported_zero (hq (univ.erase a) (by omega) (by omega)) H _ hrel
  intro i hi
  simp at hi
  rwa [hi]



/-- Weighted momentum sum. -/
def total (q : ι → V) : (ι → ℝ) →ₗ[ℝ] V where
  toFun x := ∑ i, x i • q i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' t x := by simp [smul_sum, mul_smul]

abbrev Scales (q : ι → V) := LinearMap.ker (total q)

def project (q : ι → V) (S : Finset ι) : Scales q →ₗ[ℝ] (S → ℝ) where
  toFun x i := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All assignments of the free scales have unique closed lifts. -/
theorem chart {q : ι → V} (hq : Generic q)
    (hn : finrank ℝ V < Fintype.card ι)
    (S : Finset ι) (hS : S.card = Fintype.card ι - finrank ℝ V) :
    Function.Bijective (project q S) := by
  classical
  have hc : Sᶜ.card = finrank ℝ V := by rw [card_compl]; omega
  have hi : Function.Injective (project q S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x h
    apply Subtype.ext
    apply supported_zero (hq Sᶜ (by omega) (by omega)) x.val _ x.property
    intro i hi
    have hm : i ∈ S := by simpa using hi
    exact congrFun h ⟨i, hm⟩
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  have ht := (total q).finrank_range_add_finrank_ker
  have hr := (LinearMap.range (total q)).finrank_le
  rw [finrank_pi] at ht
  have he : finrank ℝ (Scales q) = finrank ℝ (S → ℝ) := by
    rw [finrank_pi, Fintype.card_coe] at hl ⊢
    unfold Scales at *
    omega
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩



/-- The dimension of the scale kernel, determined without a chosen basis. -/
theorem dim_scales {q : ι → V} (hq : Generic q)
    (hn : finrank ℝ V < Fintype.card ι) :
    finrank ℝ (Scales q) = Fintype.card ι - finrank ℝ V := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (show Fintype.card ι - finrank ℝ V ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  rw [(LinearEquiv.ofBijective _ (chart hq hn S hS)).finrank_eq, finrank_pi, Fintype.card_coe, hS]

open MvPolynomial

/-- Write a linear functional as a coordinate polynomial. -/
def linearPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (f : (σ → ℝ) →ₗ[ℝ] ℝ) :
    MvPolynomial σ ℝ :=
  ∑ i, C (f (Pi.single i 1)) * X i

theorem eval_linearPoly {σ : Type*} [Fintype σ] [DecidableEq σ] (f : (σ → ℝ) →ₗ[ℝ] ℝ)
    (x : σ → ℝ) : aeval x (linearPoly f) = f x := by
  have hx : ∑ i, x i • (Pi.single i 1 : σ → ℝ) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [linearPoly, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  conv => rhs; rw [← hx, map_sum]
  simp [mul_comm]

/-- Pull the i-th coordinate back through a choice of basis of the kernel. -/
def coordinate {q : ι → V} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) (i : ι) : MvPolynomial σ ℝ :=
  linearPoly ((LinearMap.proj i).comp ((Scales q).subtype.comp e.toLinearMap))

omit [FiniteDimensional ℝ V] in
theorem eval_coordinate {q : ι → V} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) (i : ι) (x : σ → ℝ) :
    aeval x (coordinate e i) = (e x).val i := eval_linearPoly _ x

/-- Recover exactly the general-position hypothesis used in the degree proof. -/
theorem scales_general {q : ι → V} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hq : Generic q) (hn : finrank ℝ V < Fintype.card ι)
    (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) :
    Degrees.GeneralPosition univ (coordinate e) (Fintype.card ι - finrank ℝ V) := by
  intro S _ hS
  exact ⟨e.trans (LinearEquiv.ofBijective _ (chart hq hn S hS)),
    fun x i => (eval_coordinate e i x).symm⟩


end GravityAction.Momenta
