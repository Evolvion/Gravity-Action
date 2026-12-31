import GravityAction.Momenta
import GravityAction.Polarization

/-!
The mixed-jet equations in Lemma 4. A label in S marks a fourth jet.
The other labels mark third jets. The calculation uses the two polarized
divergence identities, symmetry of the output and continuity as the
covectors vary. It does not impose a rank assumption at degenerate data.
-/
noncomputable section
namespace GravityAction.Mixed
open Finset Module Submodule Polarization

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

def Full (p : ι → V) : Prop :=
  ∀ S : Finset ι, S.card ≤ finrank ℝ V → LinearIndepOn ℝ p (S : Set ι)

omit [Fintype ι] [DecidableEq ι] in
theorem Full.kills {p : ι → V} (hp : Full p) {S : Finset ι}
    (hs : S.card = finrank ℝ V) (hn : S.Nonempty)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (B : V →ₗ[ℝ] Z)
    (hb : ∀ i ∈ S, B (p i) = 0) : B = 0 := by
  let : Nonempty S := hn.to_subtype
  have hi : LinearIndependent ℝ (fun i : S => p i) := hp S hs.le
  have he := hi.span_eq_top_of_card_eq_finrank (by rwa [Fintype.card_coe])
  suffices hh : (⊤ : Submodule ℝ V) ≤ LinearMap.ker B from
    LinearMap.ext fun _ => hh mem_top
  rw [← he]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hb _ i.property

omit [DecidableEq ι] in
theorem Full.all {p : ι → V} (hp : Full p) (hd : 0 < finrank ℝ V)
    (hn : finrank ℝ V ≤ Fintype.card ι)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (B : V →ₗ[ℝ] Z)
    (hb : ∀ i, B (p i) = 0) : B = 0 := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show finrank ℝ V ≤ (univ : Finset ι).card by simpa using hn)
  exact hp.kills hs (card_pos.mp (by omega)) B (fun i _ => hb i)

omit [DecidableEq ι] in
/-- The extra slot absorbs the sum in the fixed-sum perturbation lemma. -/
theorem full_in [FiniteDimensional ℝ V] (U : Set (ι → V)) (ho : IsOpen U) (x : ι → V) (hx : x ∈ U) :
    ∃ p ∈ U, Full p := by
  let f (z : Option ι → V) (i : ι) := z (some i)
  have hc : Continuous f := continuous_pi fun _ => continuous_apply _
  let z : Option ι → V := (Option.elim · 0 x)
  have hz : z ∈ f ⁻¹' U := hx
  obtain ⟨q,hq,_,hg⟩ := Momenta.generic_in _ (ho.preimage hc) z hz
  refine ⟨f q,hq,fun S hS => ?_⟩
  let j : ι ↪ Option ι := ⟨some,Option.some_injective ι⟩
  have hs : (S.map j).card < Fintype.card (Option ι) := by
    rw [card_map,Fintype.card_option]
    exact Nat.lt_succ_of_le (card_le_univ S)
  have hi := hg (S.map j) hs (by simpa using hS)
  let a : S → ↥(S.map j) := fun i => ⟨j i,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  have ha : Function.Injective a :=
    fun _ _ he => Subtype.ext (j.injective (congrArg Subtype.val he))
  exact LinearIndependent.comp hi a ha

variable {m : ℕ} {p : ι → V} {Y : Finset ι → Pairing V}

/-- Polarized order-five and mixed divergence equations, (7) and (8). -/
structure System (m : ℕ) (p : ι → V) (Y : Finset ι → Pairing V) : Prop where
  sym : ∀ S, S.card = m → ∀ x y, Y S x y = Y S y x
  pure : ∀ S, S.card = m → ∀ i ∈ S, Y S (p i) = 0
  mixed : ∀ L : Finset ι, L.card = m + 1 → ∑ i ∈ L, Y (L.erase i) (p i) = 0

omit [Fintype ι] in
theorem System.diag (h : System m p Y) {S : Finset ι} (hs : S.card = m)
    (j : ι) : Y S (p j) (p j) = 0 := by
  by_cases hj : j ∈ S
  · rw [h.pure S hs j hj,LinearMap.zero_apply]
  have he := h.mixed (insert j S) (by rw [card_insert_of_notMem hj,hs])
  rw [sum_insert hj,erase_insert hj] at he
  have hz := LinearMap.congr_fun he (p j)
  rw [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.zero_apply] at hz
  have hh (i : ι) (hi : i ∈ S) : Y ((insert j S).erase i) (p i) (p j) = 0 := by
    have hc : ((insert j S).erase i).card = m := by
      rw [card_erase_of_mem (mem_insert_of_mem hi),card_insert_of_notMem hj,hs]
      omega
    rw [h.sym _ hc,h.pure _ hc j (mem_erase.mpr ⟨fun he => hj (he.symm ▸ hi),mem_insert_self _ _⟩),
      LinearMap.zero_apply]
  rwa [sum_eq_zero hh,add_zero] at hz

/-- A single extra covector suffices for the one-dimensional quotient. -/
theorem System.codim_one (h : System m p Y) (hp : Full p) (hd : m+1 = finrank ℝ V)
    (hn : m+1 ≤ Fintype.card ι) {S : Finset ι} (hs : S.card = m) : Y S = 0 := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset ι).card by rw [card_univ]; omega)
  have hc : (insert j S).card = finrank ℝ V := by rw [card_insert_of_notMem hj, hs, hd]
  have hne := insert_nonempty j S
  apply hp.kills hc hne
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · apply hp.kills hc hne
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact h.diag hs _
    · rw [h.sym S hs,h.pure S hs b hb,LinearMap.zero_apply]
  · exact h.pure S hs a ha

theorem System.none (h : System 0 p Y) (hp : Full p) (hd : 0 < finrank ℝ V)
    (hn : finrank ℝ V ≤ Fintype.card ι) : Y ∅ = 0 := by
  apply hp.all hd hn
  intro i
  simpa using h.mixed {i} (by simp)

omit [Fintype ι] in
theorem System.skew (h : System 1 p Y) (i j k : ι) :
    Y {i} (p j) (p k) + Y {j} (p i) (p k) = 0 := by
  by_cases he : i = j
  · subst i
    simp [h.pure _ (card_singleton j) j (mem_singleton_self j)]
  have hh := h.mixed {i,j} (card_pair he)
  have hz : Y {j} (p i) + Y {i} (p j) = 0 := by
    have hj : ({i,j} : Finset ι).erase j = {i} := by
      rw [pair_comm,erase_insert (by simpa using Ne.symm he)]
    simpa [he,hj] using hh
  rw [add_comm]
  exact LinearMap.congr_fun hz _

theorem System.one (h : System 1 p Y) (hp : Full p) (hd : 0 < finrank ℝ V)
    (hn : finrank ℝ V ≤ Fintype.card ι) (i : ι) : Y {i} = 0 := by
  apply hp.all hd hn
  intro j
  apply hp.all hd hn
  intro k
  have hs (a b c : ι) := h.sym _ (card_singleton a) (p b) (p c)
  linear_combination
    (h.skew i j k - h.skew j k i + h.skew k i j + hs j k i + hs k j i + hs i j k) / 2

/-- With one relation on D+1 covectors, every coefficient is nonzero. -/
theorem Full.relation [FiniteDimensional ℝ V] (hp : Full p)
    (hn : Fintype.card ι = finrank ℝ V + 1) :
    ∃ t : ι → ℝ, (∀ i, t i ≠ 0) ∧ ∑ i, t i • p i = 0 := by
  have hnli : ¬ LinearIndependent ℝ p := by
    intro hi
    have := hi.fintype_card_le_finrank
    omega
  obtain ⟨t,ht,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hnli
  refine ⟨t,fun j hj => ?_,ht⟩
  let S := (univ : Finset ι).erase j
  have hs : S.card ≤ finrank ℝ V := by simp [S,hn]
  have hz : t = 0 := Momenta.supported_zero (hp S hs) t (by
    intro k hk
    have hkj : k = j := by simpa [S] using hk
    rwa [hkj]) ht
  exact hi (congrFun hz i)

omit [Fintype ι] [DecidableEq ι] in
theorem triple (B : Pairing V) (hs : ∀ x y, B x y = B y x)
    {x y z : V} (hx : B x x = 0) (hy : B y y = 0) (hz : B z z = 0)
    {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : u • B x + v • B y + w • B z = 0) :
    B x y = 0 ∧ B x z = 0 ∧ B y z = 0 := by
  have eq (a : V) := LinearMap.congr_fun he a
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at eq
  have h₁ := eq x
  have h₂ := eq y
  have h₃ := eq z
  rw [hx, hs y x, hs z x] at h₁
  rw [hy, hs z y] at h₂
  rw [hz] at h₃
  have hxy : B x y = 0 := by
    apply (mul_eq_zero.mp (show (2*u*v) * B x y = 0 by
      linear_combination u*h₁ + v*h₂ - w*h₃)).resolve_left
    exact mul_ne_zero (mul_ne_zero two_ne_zero hu) hv
  simp only [hxy,mul_zero,zero_add] at h₁ h₂
  exact ⟨hxy,(mul_eq_zero.mp h₁).resolve_left hw,(mul_eq_zero.mp h₂).resolve_left hw⟩

/-- The difficult row D = 4, m = 2, ℓ = 3. Only a three-vector
calculation remains after removing the fourth-jet labels. -/
theorem System.codim_two [FiniteDimensional ℝ V] (h : System m p Y) (hp : Full p)
    (hd : m+2 = finrank ℝ V) (hn : Fintype.card ι = m+3)
    {S : Finset ι} (hs : S.card = m) : Y S = 0 := by
  obtain ⟨t,ht,he⟩ := hp.relation (by omega)
  have hc : Sᶜ.card = 3 := by rw [card_compl]; omega
  obtain ⟨i,j,k,hij,hik,hjk,hc⟩ := card_eq_three.mp hc
  have hz : ∑ l ∈ S, t l • Y S (p l) = 0 :=
    sum_eq_zero fun l hl => by rw [h.pure S hs _ hl,smul_zero]
  have hb := congrArg (Y S) he
  rw [map_sum,map_zero] at hb
  simp only [map_smul] at hb
  rw [← sum_add_sum_compl S, hz, zero_add,hc] at hb
  simp [hij,hik,hjk,← add_assoc] at hb
  obtain ⟨xy,xz,yz⟩ := triple _ (h.sym S hs) (h.diag hs i) (h.diag hs j)
    (h.diag hs k) (ht i) (ht j) (ht k) hb
  have other {l : ι} (hl : l ∉ S) : l = i ∨ l = j ∨ l = k := by
    have := mem_compl.mpr hl
    simpa [hc] using this
  apply hp.all (by omega) (by omega)
  intro a
  by_cases ha : a ∈ S
  · exact h.pure S hs _ ha
  apply hp.all (by omega) (by omega)
  intro b
  by_cases hbb : b ∈ S
  · rw [h.sym S hs,h.pure S hs _ hbb,LinearMap.zero_apply]
  rcases other ha with rfl|rfl|rfl <;> rcases other hbb with rfl|rfl|rfl <;>
    first | exact h.diag hs _ | assumption | rwa [h.sym S hs]

/-- The seven rows of the weight table are encoded by
ℓ = 2(D−m)−1. The conclusion holds at every tuple, including tuples
where no subset of the prescribed size is independent. -/
theorem rows [FiniteDimensional ℝ V] (D : ℕ) (hd : finrank ℝ V = D) (dim : D = 3 ∨ D = 4)
    (hm : m < D) (size : Fintype.card ι = m + (2*(D-m)-1))
    (F : (ι → V) → Finset ι → Pairing V) (eq : ∀ p, System m p (F p))
    (hc : ∀ S x y, Continuous fun p => F p S x y)
    (p : ι → V) (S : Finset ι) (hs : S.card = m) : F p S = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change F p S x y = 0
  by_contra hn
  obtain ⟨q,hq,hf⟩ := full_in {z | F z S x y ≠ 0}
    (isOpen_ne_fun (hc S x y) continuous_const) p hn
  apply hq
  have he : F q S = 0 := by
    have hh := eq q
    have hcases : m = 0 ∨ m = 1 ∨ m + 1 = D ∨ (m + 2 = D ∧ Fintype.card ι = m + 3) := by
      omega
    rcases hcases with rfl|rfl|ha|⟨ha,hb⟩
    · rw [card_eq_zero.mp hs]
      exact hh.none hf (by omega) (by omega)
    · obtain ⟨a,rfl⟩ := card_eq_one.mp hs
      exact hh.one hf (by omega) (by omega) a
    · exact hh.codim_one hf (by omega) (by omega) hs
    · exact hh.codim_two hf (by omega) hb hs
  rw [he]
  rfl

end GravityAction.Mixed
