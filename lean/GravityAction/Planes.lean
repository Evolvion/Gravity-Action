import GravityAction.Closure
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Fintype.Sum

/-!
Choice of representatives in Lemma 5. Work in a basis of each prescribed
plane whose wedge is its prescribed bivector. In those coordinates the
constraint on a representative is a determinant equal to one. An affine
line and its reciprocal replace an argument about possible denominators.
-/
noncomputable section
namespace GravityAction.Planes
open Polynomial Filter Topology

abbrev Pair := ℝ × ℝ
abbrev Tuple (ι : Type*) := ι → Pair
abbrev Fibre (ι : Type*) := Submodule ℝ (Tuple ι)

def det (x y : Pair) : ℝ := x.1*y.2 - x.2*y.1

theorem reciprocal (f g : ℝ[X]) (h : ∀ t : ℝ, t ≠ 0 → f.eval t = g.eval t⁻¹) :
    f.eval 0 = g.eval 0 := by
  have ht : Tendsto (fun t => f.eval t) atTop (𝓝 (g.eval 0)) := by
    refine (g.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr' ?_
    exact (eventually_gt_atTop 0).mono fun t ht => (h t ht.ne').symm
  have hd : f.degree ≤ 0 := le_of_not_gt fun hh =>
    not_tendsto_nhds_of_tendsto_atTop (f.abs_tendsto_atTop hh) _ ht.abs
  apply tendsto_nhds_unique _ ht
  rw [eq_C_of_degree_le_zero hd]
  simp only [eval_C]
  exact tendsto_const_nhds

variable {ι : Type*} {A : Fibre ι} {f : Tuple ι → Tuple ι → ℝ}

def Partners (p y : Tuple ι) : Prop := ∀ i, det (p i) (y i) = 1

structure Invariant (A : Fibre ι) (f : Tuple ι → Tuple ι → ℝ) : Prop where
  shear : ∀ p ∈ A, ∀ y (t : ι → ℝ), f p (fun i => y i + t i • p i) = f p y
  balance : ∀ p ∈ A, ∀ y, ∀ t : ℝ, t ≠ 0 → f (t • p) (t⁻¹ • y) = f p y
  line : ∀ p ∈ A, ∀ q ∈ A, ∀ y, ∃ g : ℝ[X], ∀ t : ℝ, g.eval t = f (p + t • q) y

theorem difference (x y z : Pair) (hy : det x y = 1) (hz : det x z = 1) :
    z = y + det z y • x := by
  unfold det at *
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination y.1*hz - z.1*hy
  · linear_combination y.2*hz - z.2*hy

theorem Invariant.change (h : Invariant A f) {p y z : Tuple ι}
    (hp : p ∈ A) (hy : Partners p y) (hz : Partners p z) : f p y = f p z := by
  have he : z = fun i => y i + det (z i) (y i) • p i :=
    funext fun i => difference _ _ _ (hy i) (hz i)
  exact (h.shear p hp y (fun i => det (z i) (y i))).symm.trans (congrArg (f p) he.symm)

def partner (p q : Tuple ι) : Tuple ι :=
  fun i => (det (p i) (q i))⁻¹ • q i

theorem along {p q : Tuple ι} (h : ∀ i, det (p i) (q i) ≠ 0) (t : ℝ) :
    Partners (p + t • q) (partner p q) := by
  intro i
  have hn := h i
  simp only [det] at hn
  simp only [det,partner,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  calc
    _ = ((p i).1*(q i).2 - (p i).2*(q i).1) * ((p i).1*(q i).2 - (p i).2*(q i).1)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ hn

theorem Partners.scale {p y : Tuple ι} (h : Partners p y) {t : ℝ} (ht : t ≠ 0) :
    Partners (t • p) (t⁻¹ • y) := by
  intro i
  rw [← h i]
  simp only [det,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp

theorem Invariant.cross (h : Invariant A f) {p q y z : Tuple ι}
    (hp : p ∈ A) (hq : q ∈ A) (hy : Partners p y) (hz : Partners q z)
    (hi : ∀ i, det (p i) (q i) ≠ 0) : f p y = f q z := by
  have hi' (i : ι) : det (q i) (p i) ≠ 0 := by
    rw [show det (q i) (p i) = -det (p i) (q i) by unfold det; ring]
    exact neg_ne_zero.mpr (hi i)
  obtain ⟨P,hP⟩ := h.line p hp q hq (partner p q)
  obtain ⟨Q,hQ⟩ := h.line q hq p hp (partner q p)
  have he : P.eval 0 = Q.eval 0 := by
    apply reciprocal
    intro t ht
    have hu := A.add_mem hq (A.smul_mem t⁻¹ hp)
    rw [hP,hQ,← h.balance _ hu (partner q p) t ht]
    have hs : t • (q + t⁻¹ • p) = p + t • q := by
      rw [smul_add,smul_smul,mul_inv_cancel₀ ht,one_smul,add_comm]
    have hv := (along hi' t⁻¹).scale ht
    rw [hs] at hv ⊢
    exact h.change (A.add_mem hp (A.smul_mem t hq)) (along hi t) hv
  simp only [hP,hQ,zero_smul,add_zero] at he
  have hp' : Partners p (partner p q) := by simpa using along hi 0
  have hq' : Partners q (partner q p) := by simpa using along hi' 0
  exact (h.change hp hy hp').trans (he.trans (h.change hq hq' hz))

def evalDet (A : Fibre ι) (p : Tuple ι) (i : ι) : A →ₗ[ℝ] ℝ where
  toFun x := det (p i) (x.val i)
  map_add' x y := by simp [det]; ring
  map_smul' t x := by simp [det]; ring

/-- Each plane projection is onto. In particular no leg is forced to zero. -/
def Onto (A : Fibre ι) := ∀ i, ∀ u : Pair, ∃ x : A, x.val i = u

theorem witness (ha : Onto A) {p y : Tuple ι} (hy : Partners p y)
    (i : ι) : ∃ x, evalDet A p i x ≠ 0 := by
  obtain ⟨x,hx⟩ := ha i (y i)
  refine ⟨x,?_⟩
  change det (p i) (x.val i) ≠ 0
  rw [hx,hy i]
  exact one_ne_zero

/-- Independence on the full fibre, even when some corresponding
momenta are parallel. A third representative avoids both sets of lines. -/
theorem Invariant.independent [Fintype ι] (h : Invariant A f) (ha : Onto A)
    {p q y z : Tuple ι} (hp : p ∈ A) (hq : q ∈ A) (hy : Partners p y)
    (hz : Partners q z) : f p y = f q z := by
  let L : ι ⊕ ι → A →ₗ[ℝ] ℝ := Sum.elim (evalDet A p) (evalDet A q)
  have he (j) : ∃ x, L j x ≠ 0 := by
    cases j with
    | inl i => exact witness ha hy i
    | inr i => exact witness ha hz i
  obtain ⟨r,hr⟩ := Closure.avoid L he
  have hpr (i : ι) : det (p i) (r.val i) ≠ 0 := hr (.inl i)
  have hqr (i : ι) : det (q i) (r.val i) ≠ 0 := hr (.inr i)
  have hrp (i : ι) : det (r.val i) (p i) ≠ 0 := by
    rw [show det (r.val i) (p i) = -det (p i) (r.val i) by unfold det; ring]
    exact neg_ne_zero.mpr (hpr i)
  have hw : Partners r.val (partner r.val p) := by simpa using along hrp 0
  exact (h.cross hp r.property hy hw hpr).trans (h.cross hq r.property hz hw hqr).symm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

def total (L : ι → Pair →ₗ[ℝ] V) : Tuple ι →ₗ[ℝ] V where
  toFun p := ∑ i, L i (p i)
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' t p := by simp [Finset.smul_sum]

/-- Every deletion still spans the ambient covector space. -/
def Cover (L : ι → Pair →ₗ[ℝ] V) : Prop :=
  ∀ i, Submodule.span ℝ {v | ∃ j, j ≠ i ∧ ∃ x, L j x = v} = ⊤

variable {L : ι → Pair →ₗ[ℝ] V}

theorem Cover.solve (h : Cover L) (i : ι) (v : V) :
    ∃ p : Tuple ι, p i = 0 ∧ total L p = v := by
  classical
  let S := LinearMap.ker (LinearMap.proj i : Tuple ι →ₗ[ℝ] Pair)
  have he : (⊤ : Submodule ℝ V) ≤ S.map (total L) := by
    rw [← h i]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hji,x,rfl⟩
    refine ⟨Pi.single j x,?_,?_⟩
    · change (Pi.single j x : Tuple ι) i = 0
      exact Pi.single_eq_of_ne hji.symm _
    · simp [total,Pi.single_apply,apply_ite]
  exact he (Submodule.mem_top : v ∈ ⊤)

theorem Cover.onto (h : Cover L) : Onto (LinearMap.ker (total L)) := by
  classical
  intro i x
  obtain ⟨p,hp,he⟩ := h.solve i (-L i x)
  have hs : total L (Pi.single i x) = L i x := by simp [total,Pi.single_apply,apply_ite]
  refine ⟨⟨p + Pi.single i x, ?_⟩,?_⟩
  · rw [LinearMap.mem_ker,map_add,he,hs,neg_add_cancel]
  · simp [hp]

/-- Existence of a closed representative with all legs nonzero. -/
theorem representatives (h : Onto A) : ∃ p ∈ A, ∃ y, Partners p y := by
  let p : Tuple ι := fun _ => (1,0)
  have hp : Partners p (fun _ => (0,1)) := by intro i; simp [det,p]
  obtain ⟨q,hq⟩ := Closure.avoid (evalDet A p) (witness h hp)
  have hn (i : ι) : det (q.val i) (p i) ≠ 0 := by
    rw [show det (q.val i) (p i) = -det (p i) (q.val i) by unfold det; ring]
    exact neg_ne_zero.mpr (hq i)
  exact ⟨q.val,q.property,partner q.val p,by simpa using along hn 0⟩

/-- Lemma 5, first conclusion, for any finite collection of frames. -/
theorem constant (h : Cover L) (hi : Invariant (LinearMap.ker (total L)) f) :
    ∃ c : ℝ, ∀ p y, total L p = 0 → Partners p y → f p y = c := by
  obtain ⟨p,hp,y,hy⟩ := representatives h.onto
  exact ⟨f p y,fun _ _ hq hz => hi.independent h.onto hq hp hz hy⟩

end GravityAction.Planes
