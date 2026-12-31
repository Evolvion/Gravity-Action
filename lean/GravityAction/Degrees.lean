import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
Interpolation for hyperplanes in general position and the resulting degree estimates.

The argument works directly with homogeneous multivariate polynomials over an
infinite field. Products of distinct forms span through the interpolation
degree. At the intersection indexed by the complementary forms just one
such product is nonzero.
-/

namespace GravityAction.Degrees
open MvPolynomial Finset Submodule

variable {ι σ K : Type*} [Field K]

/-- Every choice of s forms gives linear coordinates on the parameter space. -/
def GeneralPosition (J : Finset ι) (ℓ : ι → MvPolynomial σ K) (s : ℕ) : Prop :=
  ∀ S : Finset ι, S ⊆ J → S.card = s →
    ∃ e : (σ → K) ≃ₗ[K] (S → K), ∀ x i, e x i = aeval x (ℓ i)

variable {J : Finset ι} {ℓ : ι → MvPolynomial σ K} {s d : ℕ}

/-- An intersection of s−1 kernels contains a point on no other hyperplane. -/
theorem GeneralPosition.point (h : GeneralPosition J ℓ s) (hJ : s ≤ J.card)
    {S : Finset ι} (hS : S ⊆ J) (hs : S.card + 1 = s) :
    ∃ x : σ → K, ∀ i ∈ J, aeval x (ℓ i) = 0 ↔ i ∈ S := by
  classical
  obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < J.card by omega)
  obtain ⟨e, he⟩ := h (insert i S) (insert_subset hi hS)
    (by rw [card_insert_of_notMem hi', hs])
  let i₀ : ↥(insert i S) := ⟨i, mem_insert_self _ _⟩
  let x := e.symm (Pi.single i₀ 1)
  have ex : e x = Pi.single i₀ 1 := e.apply_symm_apply _
  have hx : x ≠ 0 := by
    intro hz
    have hz' := congrFun ex i₀
    simp [hz] at hz'
  have van : ∀ j ∈ S, aeval x (ℓ j) = 0 := by
    intro j hj
    let j₀ : ↥(insert i S) := ⟨j, mem_insert_of_mem hj⟩
    have hne : j₀ ≠ i₀ := fun heq => hi' ((show j = i from congrArg Subtype.val heq) ▸ hj)
    exact (he x j₀).symm.trans ((congrFun ex j₀).trans (Pi.single_eq_of_ne hne _))
  refine ⟨x, fun j hj => ⟨fun hz => ?_, van j⟩⟩
  by_contra hj'
  obtain ⟨e', he'⟩ := h (insert j S) (insert_subset hj hS)
    (by rw [card_insert_of_notMem hj', hs])
  apply hx
  apply (e'.map_eq_zero_iff).mp
  funext k
  rw [he']
  rcases mem_insert.mp k.property with hkj | hk
  · exact hkj.symm ▸ hz
  · exact van _ hk

variable [Infinite K]

/-- At least s of the original labels remain available, so every linear
polynomial is a linear combination of the remaining forms. -/
theorem GeneralPosition.spans (h : GeneralPosition J ℓ s)
    {S : Finset ι} (hS : S ⊆ J) (hs : s ≤ S.card) :
    homogeneousSubmodule σ K 1 ≤ span K (Set.range (fun i : S => ℓ i)) := by
  classical
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hs
  obtain ⟨e, he⟩ := h T (Subset.trans hT hS) ht
  rw [homogeneousSubmodule_one_eq_span_X]
  apply span_le.mpr
  rintro _ ⟨a, rfl⟩
  let u : T → (T → K) := fun i j => if i = j then 1 else 0
  have rep : (X a : MvPolynomial σ K) = ∑ i : T, e.symm (u i) a • ℓ i := by
    apply MvPolynomial.funext
    intro x
    rw [← aeval_eq_eval, aeval_X, map_sum]
    simp only [map_smul, smul_eq_mul]
    have hx : x = ∑ i : T, e x i • e.symm (u i) := by
      simpa only [map_sum, map_smul, LinearEquiv.symm_apply_apply] using
        congrArg e.symm (pi_eq_sum_univ (e x))
    have hxa := congrFun hx a
    rw [Finset.sum_apply] at hxa
    exact hxa.trans (Finset.sum_congr rfl fun i _ => by
      rw [Pi.smul_apply, smul_eq_mul, he, mul_comm])
  rw [rep]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (subset_span ⟨⟨i, hT i.property⟩, rfl⟩)

/-- The product indexed by a d-element subset of a fixed family. -/
noncomputable def squarefreeProduct (ℓ : ι → MvPolynomial σ K) (P : Finset ι) (d : ℕ)
    (U : P.powersetCard d) : MvPolynomial σ K :=
  ∏ i ∈ U.val, ℓ i

/-- Each multiplication by a linear polynomial can be expanded using a
previously unused form. The set A records the factors already extracted. -/
theorem GeneralPosition.expand (h : GeneralPosition J ℓ s)
    {P : Finset ι} (hP : P ⊆ J) (hp : d + s ≤ P.card + 1)
    {A : Finset ι} (hA : A ⊆ P) {r : ℕ} (hr : A.card + r = d)
    {f : MvPolynomial σ K} (hf : f ∈ homogeneousSubmodule σ K r) :
    f * (∏ i ∈ A, ℓ i) ∈ span K (Set.range (squarefreeProduct ℓ P d)) := by
  classical
  induction r generalizing A f with
  | zero =>
    rw [homogeneousSubmodule_zero, Submodule.mem_one] at hf
    obtain ⟨c, rfl⟩ := hf
    rw [← Algebra.smul_def]
    apply Submodule.smul_mem
    exact subset_span ⟨⟨A, mem_powersetCard.mpr ⟨hA, by omega⟩⟩, rfl⟩
  | succ r ih =>
    rw [← homogeneousSubmodule_one_pow, pow_succ, homogeneousSubmodule_one_pow] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro p h₁ q h₂
      have hq := h.spans (Subset.trans (sdiff_subset : P \ A ⊆ P) hP)
        (by rw [card_sdiff_of_subset hA]; omega) h₂
      clear h₂
      induction hq using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨hi, hi'⟩ := mem_sdiff.mp i.property
        rw [mul_assoc, ← prod_insert hi']
        exact ih (insert_subset hi hA) (by rw [card_insert_of_notMem hi']; omega) h₁
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add, add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [mul_smul_comm, smul_mul_assoc]
        exact Submodule.smul_mem _ c hx
    · intro x y hx hy
      rw [add_mul]
      exact Submodule.add_mem _ hx hy

/-- The star-configuration lower bound, stated without truncated subtraction.
The conclusion is d ≥ |J| − s + 2. -/
theorem star_degree (h : GeneralPosition J ℓ s) (hs : 2 ≤ s) (hJ : s ≤ J.card)
    {f : MvPolynomial σ K} (hn : f ≠ 0) (hf : f.IsHomogeneous d)
    (hvan : ∀ S : Finset ι, S ⊆ J → S.card + 1 = s →
      ∀ x : σ → K, (∀ i ∈ S, aeval x (ℓ i) = 0) → aeval x f = 0) :
    J.card + 2 ≤ d + s := by
  classical
  by_contra! hsmall
  obtain ⟨P, hP, hp⟩ := exists_subset_card_eq
    (show d + s - 1 ≤ J.card by omega)
  have he := h.expand hP (d := d) (by omega) (empty_subset _) (r := d)
    (by simp) ((mem_homogeneousSubmodule _ _).mpr hf)
  rw [prod_empty, mul_one] at he
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).mp he
  have hc0 : ∀ U, c U = 0 := by
    intro U
    obtain ⟨hu, hu'⟩ := mem_powersetCard.mp U.property
    have hS : P \ U.val ⊆ J := Subset.trans sdiff_subset hP
    have hsize : (P \ U.val).card + 1 = s := by rw [card_sdiff_of_subset hu]; omega
    obtain ⟨x, hx⟩ := h.point hJ hS hsize
    have hz := hvan _ hS hsize x (fun i hi => (hx i (hS hi)).mpr hi)
    rw [← hc, map_sum, Fintype.sum_eq_single U] at hz
    · rw [map_smul, smul_eq_mul] at hz
      apply (mul_eq_zero.mp hz).resolve_right
      rw [squarefreeProduct, map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi hi'
      exact (mem_sdiff.mp ((hx i (hP (hu hi))).mp hi')).2 hi
    · intro V hV
      obtain ⟨hv, hv'⟩ := mem_powersetCard.mp V.property
      have hdiff : ¬ V.val ⊆ U.val := by
        intro hsub
        exact hV (Subtype.ext (eq_of_subset_of_card_le hsub (by omega)))
      obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hdiff
      rw [map_smul, squarefreeProduct, map_prod]
      have hzero := (hx i (hP (hv hi))).mpr (mem_sdiff.mpr ⟨hv hi, hi'⟩)
      rw [Finset.prod_eq_zero hi hzero, smul_zero]
  apply hn
  rw [← hc]
  simp [hc0]

omit [Infinite K] in
theorem GeneralPosition.nonzero (h : GeneralPosition J ℓ s) (hs : 1 ≤ s)
    (hJ : s ≤ J.card) {i : ι} (hi : i ∈ J) : ℓ i ≠ 0 := by
  classical
  obtain ⟨T, ht, hT, hsT⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hi) (by rwa [card_singleton]) hJ
  obtain ⟨e, he⟩ := h T hT hsT
  let i₀ : T := ⟨i, ht (mem_singleton_self _)⟩
  have ha : aeval (e.symm 1) (ℓ i₀) = 1 := by rw [← he, e.apply_symm_apply]; rfl
  change aeval (e.symm 1) (ℓ i) = 1 at ha
  intro hi0
  simp [hi0] at ha

variable [Fintype σ]

/-- Recover linear homogeneity of each polynomial from the coordinate maps. -/
theorem GeneralPosition.linear (h : GeneralPosition J ℓ s) (hs : 1 ≤ s)
    (hJ : s ≤ J.card) {i : ι} (hi : i ∈ J) : (ℓ i).IsHomogeneous 1 := by
  classical
  obtain ⟨T, ht, hT, hsT⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hi) (by rwa [card_singleton]) hJ
  obtain ⟨e, he⟩ := h T hT hsT
  let i₀ : T := ⟨i, ht (mem_singleton_self _)⟩
  let u : σ → (σ → K) := fun j k => if j = k then 1 else 0
  have hform : ℓ i = ∑ j : σ, e (u j) i₀ • (X j : MvPolynomial σ K) := by
    apply MvPolynomial.funext
    intro x
    change eval x (ℓ i₀) = _
    rw [← aeval_eq_eval, ← he, map_sum]
    simp only [map_smul, smul_eq_mul, aeval_X]
    have hx : e x = ∑ j : σ, x j • e (u j) := by
      simpa only [map_sum, map_smul] using congrArg e (pi_eq_sum_univ x)
    have hxi := congrFun hx i₀
    rw [Finset.sum_apply] at hxi
    exact hxi.trans (Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply, smul_eq_mul, mul_comm])
  rw [hform]
  apply IsHomogeneous.sum
  intro j _
  rw [smul_eq_C_mul]
  exact (isHomogeneous_X K j).C_mul _

/-- Distinct coordinate forms are relatively prime, including in dimension two. -/
theorem GeneralPosition.relPrime (h : GeneralPosition J ℓ s) (hs : 2 ≤ s)
    (hJ : s ≤ J.card) {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    IsRelPrime (ℓ i) (ℓ j) := by
  classical
  have hi0 := h.nonzero (by omega) hJ hi
  have irr : Irreducible (ℓ i) := by
    apply irreducible_of_totalDegree_eq_one ((h.linear (by omega) hJ hi).totalDegree hi0)
    intro c hc
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    apply hi0
    exact MvPolynomial.ext _ _ (by simpa using hc)
  apply irr.isRelPrime_iff_not_dvd.mpr
  obtain ⟨T, ht, hT, hsT⟩ := exists_subsuperset_card_eq
    (insert_subset hi (singleton_subset_iff.mpr hj)) (by rwa [card_pair hne]) hJ
  obtain ⟨e, he⟩ := h T hT hsT
  let i₀ : T := ⟨i, ht (mem_insert_self _ _)⟩
  let j₀ : T := ⟨j, ht (mem_insert_of_mem (mem_singleton_self _))⟩
  let x := e.symm (Pi.single j₀ 1)
  have ex : e x = Pi.single j₀ 1 := e.apply_symm_apply _
  have hx : aeval x (ℓ i) = 0 := by
    change aeval x (ℓ i₀) = 0
    rw [← he, ex, Pi.single_eq_of_ne (show i₀ ≠ j₀ from fun h' => hne (congrArg Subtype.val h'))]
  have hy : aeval x (ℓ j) = 1 := by
    change aeval x (ℓ j₀) = 1
    rw [← he, ex, Pi.single_eq_same]
  rintro ⟨r, hr⟩
  rw [hr, map_mul, hx, zero_mul] at hy
  exact zero_ne_one hy

/-- Independent multiplicity obligations on each label combine into
divisibility by the product, giving an additive total-degree bound. -/
theorem GeneralPosition.multiplicities (h : GeneralPosition J ℓ s) (hs : 2 ≤ s)
    (hJ : s ≤ J.card) (m : ι → ℕ) {p : MvPolynomial σ K}
    (hd : ∀ i ∈ J, ℓ i ^ m i ∣ p) :
    (∏ i ∈ J, ℓ i ^ m i) ∣ p ∧ (∏ i ∈ J, ℓ i ^ m i) ≠ 0 ∧
      (∏ i ∈ J, ℓ i ^ m i).IsHomogeneous (∑ i ∈ J, m i) := by
  refine ⟨Finset.prod_dvd_of_isRelPrime ?_ hd, Finset.prod_ne_zero_iff.mpr ?_,
    IsHomogeneous.prod J _ m ?_⟩
  · intro i hi j hj hij
    exact (h.relPrime hs hJ hi hj hij).pow
  · exact fun i hi => pow_ne_zero _ (h.nonzero (by omega) hJ hi)
  · intro i hi
    simpa only [one_mul] using (h.linear (by omega) hJ hi).pow (m i)

omit [Infinite K] [Fintype σ] in
/-- Dividing a homogeneous polynomial by a nonzero homogeneous factor
leaves a homogeneous quotient of the predicted degree. -/
theorem homogeneous_quotient {a b : MvPolynomial σ K} {m n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a.IsHomogeneous m)
    (hab : (a * b).IsHomogeneous n) :
    m + b.totalDegree = n ∧ b.IsHomogeneous b.totalDegree := by
  have hn := hab.totalDegree (mul_ne_zero ha hb)
  rw [totalDegree_mul_of_isDomain ha hb, ha'.totalDegree ha] at hn
  refine ⟨hn, ?_⟩
  have he : b = homogeneousComponent b.totalDegree b := by
    apply mul_left_cancel₀ ha
    calc
      a * b = homogeneousComponent n (a * b) := (homogeneousComponent_eq_self hab).symm
      _ = homogeneousComponent n
          (a * ∑ i ∈ range (b.totalDegree + 1), homogeneousComponent i b) := by
        rw [sum_homogeneousComponent]
      _ = a * homogeneousComponent b.totalDegree b := by
        rw [Finset.mul_sum, map_sum, Finset.sum_eq_single b.totalDegree]
        · exact homogeneousComponent_eq_self (hn ▸ ha'.mul
            (homogeneousComponent_isHomogeneous b.totalDegree b))
        · intro i _ hi
          exact (homogeneousComponent_of_mem (ha'.mul
            (homogeneousComponent_isHomogeneous i b))).trans (by split <;> first | omega | rfl)
        · intro hi
          exact False.elim (hi (mem_range.mpr (by omega)))
  have hb' := homogeneousComponent_isHomogeneous b.totalDegree b
  rw [← he] at hb'
  exact hb'

/-- The momentum identity in coordinates on the scale kernel. For each
parameter x the vector with entries ℓᵢ(x)Hᵢ(x) belongs to that same kernel. -/
def InKernel (J : Finset ι) (ℓ H : ι → MvPolynomial σ K) : Prop :=
  ∀ x : σ → K, ∃ y : σ → K, ∀ i ∈ J,
    aeval y (ℓ i) = aeval x (ℓ i * H i)

variable {a j : ι} {H : ι → MvPolynomial σ K} {D W : ℕ}

/-- Cancel the common factor as a polynomial identity, before evaluation
at an intersection where that factor vanishes. -/
theorem GeneralPosition.cancel_at_intersection (h : GeneralPosition J ℓ s)
    (hs : 2 ≤ s) (hJ : s ≤ J.card) (ha : a ∈ J) (hj : j ∈ J)
    (hzero : H a = 0) (hker : InKernel J ℓ H)
    {G r : MvPolynomial σ K} (hG : G ≠ 0) (hd : ∀ i ∈ J, G ∣ H i)
    (hr : H j = G * r)
    {S : Finset ι} (hS : S ⊆ J) (haS : a ∉ S) (hsS : S.card + 1 = s)
    {x : σ → K} (hx : ∀ i ∈ S, aeval x (ℓ i) = 0) :
    aeval x (ℓ j * r) = 0 := by
  classical
  let T := insert a S
  have hT : T ⊆ J := insert_subset ha hS
  have hsize : s ≤ T.card := by simp [T, haS, hsS]
  have hspan := h.spans hT hsize ((mem_homogeneousSubmodule _ _).mpr
    (h.linear (by omega) hJ hj))
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).mp hspan
  have relation : ℓ j * H j = ∑ i : T, c i • (ℓ i * H i) := by
    apply MvPolynomial.funext
    intro z
    obtain ⟨y, hy⟩ := hker z
    rw [← aeval_eq_eval, ← hy j hj, ← hc, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, map_smul, hy i (hT i.property)]
  have divided : ∀ i : T, ∃ b : MvPolynomial σ K, ℓ i * H i = G * b ∧ aeval x b = 0 := by
    intro i
    rcases mem_insert.mp i.property with hi | hi
    · exact ⟨0, by rw [hi, hzero, mul_zero, mul_zero], map_zero _⟩
    · obtain ⟨f, hf⟩ := hd _ (hS hi)
      exact ⟨ℓ i * f, by rw [hf, mul_left_comm], by rw [map_mul, hx i hi, zero_mul]⟩
  choose b hb hb0 using divided
  have cancelled : ℓ j * r = ∑ i : T, c i • b i := by
    apply mul_left_cancel₀ hG
    rw [mul_left_comm, ← hr, relation, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hb, mul_smul_comm]
  rw [cancelled, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hb0, smul_zero]

/-- Degree estimate for the actual scaled symbols. Inputs are single-label
quadratic divisibility, the coordinate general-position property, the
momentum identity, the zero anchor and one nonzero homogeneous symbol.
No simultaneous divisibility or regularity of a pointwise quotient is assumed. -/
theorem scaled_symbol_degree (h : GeneralPosition J ℓ s)
    (hs : 2 ≤ s) (hD : 1 ≤ D) (hn : J.card = D + s)
    (ha : a ∈ J) (hj : j ∈ J) (hzero : H a = 0) (hker : InKernel J ℓ H)
    (hd : ∀ i ∈ J, ∀ k ∈ J, ℓ k ^ 2 ∣ H i)
    (hnz : H j ≠ 0) (hhom : (H j).IsHomogeneous W) :
    2 * J.card + D ≤ W := by
  classical
  let G := ∏ i ∈ J, ℓ i ^ 2
  have hJ : s ≤ J.card := by omega
  have hdiv : ∀ i ∈ J, G ∣ H i :=
    fun i hi => (h.multiplicities hs hJ (fun _ => 2) (hd i hi)).1
  obtain ⟨_, hG, hGhom⟩ := h.multiplicities hs hJ (fun _ => 2) (hd j hj)
  rw [sum_const_nat (fun _ _ => rfl)] at hGhom
  obtain ⟨r, hr⟩ := hdiv j hj
  have hr0 : r ≠ 0 := fun hz => hnz (hr.trans (by rw [hz, mul_zero]))
  have hprod : (G * r).IsHomogeneous W := hr ▸ hhom
  obtain ⟨hW, hrhom⟩ := homogeneous_quotient hG hr0 hGhom hprod
  have hJ' : s ≤ (J.erase a).card := by rw [card_erase_of_mem ha]; omega
  have h' : GeneralPosition (J.erase a) ℓ s :=
    fun S hS hsS => h S (Subset.trans hS (erase_subset _ _)) hsS
  have hh := (h.linear (by omega) hJ hj).mul hrhom
  have hv : ℓ j * r ≠ 0 := mul_ne_zero (h.nonzero (by omega) hJ hj) hr0
  have bound := star_degree h' hs hJ' hv hh (by
    intro S hS hsS x hx
    apply h.cancel_at_intersection hs hJ ha hj hzero hker hG hdiv hr
      (Subset.trans hS (erase_subset _ _)) _ hsS hx
    exact fun has => notMem_erase a J (hS has))
  rw [card_erase_of_mem ha] at bound
  omega

/-- The extra cubic factor on each background label is available at the
least maximizing arity. This estimate needs no interpolation. -/
theorem background_degree (h : GeneralPosition J ℓ s) (hs : 2 ≤ s)
    (hJ : s ≤ J.card) (ha : a ∈ J) (hj : j ∈ J) (hne : a ≠ j)
    {p : MvPolynomial σ K} (hnz : p ≠ 0) (hhom : p.IsHomogeneous W)
    (hsq : ∀ i ∈ J, ℓ i ^ 2 ∣ p)
    (hcu : ∀ i ∈ J, i ≠ a → i ≠ j → ℓ i ^ 3 ∣ p) :
    3 * J.card ≤ W + 2 := by
  classical
  let A := ({a, j} : Finset ι)
  have hA : A ⊆ J := insert_subset ha (singleton_subset_iff.mpr hj)
  have hcard : A.card = 2 := card_pair hne
  let m := fun i => if i ∈ A then 2 else 3
  have hd : ∀ i ∈ J, ℓ i ^ m i ∣ p := by
    intro i hi
    by_cases hmem : i ∈ A
    · simpa [m, hmem] using hsq i hi
    · have hnot : i ≠ a ∧ i ≠ j := by simpa [A] using hmem
      simpa [m, hmem] using hcu i hi hnot.1 hnot.2
  obtain ⟨hdiv, hne0, hdeg⟩ := h.multiplicities hs hJ m hd
  have hw := totalDegree_le_of_dvd_of_isDomain hdiv hnz
  rw [hdeg.totalDegree hne0, hhom.totalDegree hnz, ← Finset.sum_sdiff hA,
    sum_const_nat (m := 3) (fun i hi => by simp [m, (mem_sdiff.mp hi).2]),
    sum_const_nat (m := 2) (fun i hi => by simp [m, hi]), card_sdiff_of_subset hA] at hw
  omega

omit [Infinite K] [Fintype σ] in
/-- Each term splits into the degree supplied by the last differentiated
background slot and at most the previous arity's degree from the other slots.
A strict gap in normalized degree then forces a cubic factor. -/
theorem cubic_of_gap {β : Type*} {I : Finset β} {r : β → ℕ} {prev : ℕ}
    (hgap : prev + 2 < W) (hterm : ∀ i ∈ I, W ≤ r i + prev)
    (t : MvPolynomial σ K) (f : β → MvPolynomial σ K) :
    t ^ 3 ∣ ∑ i ∈ I, t ^ r i * f i := by
  apply Finset.dvd_sum
  intro i hi
  have := hterm i hi
  exact dvd_mul_of_dvd_left (pow_dvd_pow t (by omega)) _

variable {B n Ktot : ℕ}

/-- The weighted sum of jet orders counts only the excess above two. -/
theorem jet_budget (I : Finset ι) (r : ι → ℕ)
    (hB : ∑ i ∈ I, (r i - 2) ≤ B) :
    ∑ i ∈ I, r i ≤ 2 * I.card + B := by
  calc
    _ ≤ ∑ i ∈ I, (2 + (r i - 2)) := Finset.sum_le_sum fun i _ => by omega
    _ ≤ _ := by rw [Finset.sum_add_distrib, sum_const_nat (fun _ _ => rfl)]; omega

/-- At the least maximizing arity the derivative budgets give n ≤ B.
At equality B = D+2 they also force the arity and the top degree. -/
theorem weight_and_equality (hn : D + 2 ≤ n) (hslots : 3 * n ≤ W + 2)
    (hbudget : W ≤ 2 * (n - 1) + B) :
    D + 2 ≤ B ∧ n ≤ B ∧ (B = D + 2 → n = D + 2 ∧ W = 3 * D + 4) := by
  omega

/-- A nonzero leading flat symbol either has more than D+2 slots, or
obeys the separately established space-form bound at the first arity. -/
theorem flat_total_degree (hD : 1 ≤ D) (hn : D + 2 ≤ n)
    (hdeg : 2 * n + D ≤ W) (hfirst : n = D + 2 → 4 * D + 5 ≤ W)
    (htotal : W ≤ Ktot) : 3 * D + 6 ≤ Ktot := by
  omega

/-- Alternatively the maximal normalized symbol suffices. With fewer
than two derivatives left for coefficients, normal coordinates reduce
the first-arity estimate to the flat case. That reduction and the flat
estimate are the explicit premise hflat. -/
theorem total_degree (hn : D + 2 ≤ n)
    (hslots : 3 * n ≤ W + 2) (htotal : W ≤ Ktot)
    (hflat : n = D + 2 → Ktot < W + 2 → 3 * D + 6 ≤ W) :
    3 * D + 6 ≤ Ktot := by
  omega

/-- In dimension four, no obstruction with at most sixteen total
derivatives can meet the first-arity flat bound. In fact Ktot ≥ 18. -/
theorem four_dimensional_exclusion (hn : 6 ≤ n)
    (hslots : 3 * n ≤ W + 2) (htotal : W ≤ Ktot)
    (hflat : n = 6 → Ktot < W + 2 → 19 ≤ W) :
    18 ≤ Ktot ∧ ¬ Ktot ≤ 16 := by
  have := total_degree (D := 4) hn hslots htotal
    (fun h₁ h₂ => le_trans (by decide : 3 * 4 + 6 ≤ 19) (hflat h₁ h₂))
  omega

/-- The order-sixteen reduction uses only the derivative budgets.
All derivatives must land on the six inputs, leaving none on coefficients. -/
theorem sixteen_reduction (hn : 6 ≤ n) (hslots : 3 * n ≤ W + 2)
    (htotal : W ≤ Ktot) (hcap : Ktot ≤ 16) :
    n = 6 ∧ W = 16 ∧ Ktot = 16 := by
  omega

/-- At eighteen total derivatives in dimension four, the only case
surviving the flat estimate is a six-input symbol of degree sixteen,
with two remaining derivatives on its coefficients. -/
theorem eighteen_reduction (hn : 6 ≤ n) (hslots : 3 * n ≤ W + 2)
    (htotal : W ≤ Ktot) (hK : Ktot = 18)
    (hflat : n = 6 → Ktot < W + 2 → 19 ≤ W) :
    n = 6 ∧ W = 16 ∧ Ktot - W = 2 := by
  omega

end GravityAction.Degrees
