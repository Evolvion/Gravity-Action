import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The degree-(2,2) obstruction in Lemma 13. A separately rotation-invariant
biquadratic with the shear identity is determined by one coordinate value.
The proof works directly for arbitrary nondegenerate real diagonal forms.
-/
noncomputable section
namespace GravityAction.Flat

abbrev Vec (ι : Type*) := ι → ℝ
abbrev Form (ι : Type*) :=
  Vec ι →ₗ[ℝ] Vec ι →ₗ[ℝ] Vec ι →ₗ[ℝ] Vec ι →ₗ[ℝ] ℝ

variable {ι : Type*} [DecidableEq ι] {g : Vec ι} {B : Form ι}
def e (i : ι) : Vec ι := Pi.single i 1

def turn (g : Vec ι) (i j : ι) (x : Vec ι) : Vec ι :=
  (g i * x i) • e j - (g j * x j) • e i

theorem skew [Fintype ι] (g x y : Vec ι) (i j : ι) :
    (∑ k, g k * turn g i j x k * y k) + (∑ k, g k * x k * turn g i j y k) = 0 := by
  simp [turn,e,Pi.single_apply,sub_mul,mul_sub,Finset.sum_sub_distrib,mul_ite,ite_mul]
  ring

variable {i j k : ι}

theorem first (h : i ≠ j) : turn g i j (e i) = g i • e j := by
  simp [turn,e,h.symm]

theorem second (h : i ≠ j) : turn g i j (e j) = -(g j • e i) := by
  simp [turn,e,h]

theorem rest (hi : k ≠ i) (hj : k ≠ j) : turn g i j (e k) = 0 := by
  simp [turn,e,hi.symm,hj.symm]

/-- The rotation condition is the polarized infinitesimal identity. -/
structure Invariant (g : Vec ι) (B : Form ι) : Prop where
  left : ∀ x y, B x y = B y x
  right : ∀ x y u v, B x y u v = B x y v u
  shear : ∀ x v, B x x x v = 0
  rotate : ∀ i j x y u v,
    B (turn g i j x) y u v + B x (turn g i j y) u v +
    B x y (turn g i j u) v + B x y u (turn g i j v) = 0

variable (hg : ∀ i, g i ≠ 0) (h : Invariant g B)
include h hg

theorem Invariant.cross (hij : i ≠ j) :
    2 * B (e i) (e j) (e i) (e j) + B (e i) (e i) (e j) (e j) = 0 := by
  have he := h.rotate i j (e i) (e i) (e i) (e j)
  simp [first hij,second hij,h.left (e j) (e i),h.shear] at he
  apply (mul_right_injective₀ (hg i))
  linarith

theorem Invariant.swap (hij : i ≠ j) :
    B (e i) (e i) (e j) (e j) = B (e j) (e j) (e i) (e i) := by
  have he := h.cross hg hij.symm
  rw [h.left (e j) (e i),h.right _ _ (e j) (e i)] at he
  linarith [h.cross hg hij]

theorem Invariant.off (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    B (e i) (e i) (e j) (e k) = 0 := by
  have he := h.rotate j k (e i) (e i) (e j) (e j)
  simp [rest hij hik,first hjk,h.right _ _ (e k) (e j)] at he
  exact he.resolve_left (hg j)

theorem Invariant.row (hij : i ≠ j) (hz : B (e i) (e i) (e j) (e j) = 0)
    (k : ι) : B (e i) (e i) (e k) (e k) = 0 := by
  by_cases hik : i = k
  · subst k; exact h.shear _ _
  by_cases hjk : j = k
  · subst k; exact hz
  have he := h.rotate j k (e i) (e i) (e j) (e k)
  simpa [rest hij hik,first hjk,second hjk,hz,hg j] using he

theorem Invariant.diagonal [Finite ι] (hij : i ≠ j) (hz : B (e i) (e i) (e j) (e j) = 0)
    (k : ι) : B (e k) (e k) = 0 := by
  have hd (l : ι) : B (e k) (e k) (e l) (e l) = 0 := by
    by_cases hik : i = k
    · subst k; exact h.row hg hij hz l
    apply h.row hg (Ne.symm hik) _ l
    rw [h.swap hg (Ne.symm hik)]
    exact h.row hg hij hz k
  apply (Pi.basisFun ℝ ι).ext
  intro l
  apply (Pi.basisFun ℝ ι).ext
  intro m
  simp only [Pi.basisFun_apply,LinearMap.zero_apply]
  change B (e k) (e k) (e l) (e m) = 0
  by_cases hkl : k = l
  · subst l; exact h.shear _ _
  by_cases hkm : k = m
  · subst m; rw [h.right,h.shear]
  by_cases hlm : l = m
  · subst m; exact hd l
  exact h.off hg hkl hkm hlm

theorem Invariant.determined [Finite ι] (hij : i ≠ j) (hz : B (e i) (e i) (e j) (e j) = 0) :
    B = 0 := by
  apply (Pi.basisFun ℝ ι).ext
  intro k
  apply (Pi.basisFun ℝ ι).ext
  intro l
  simp only [Pi.basisFun_apply,LinearMap.zero_apply]
  change B (e k) (e l) = 0
  by_cases hkl : k = l
  · subst l; exact h.diagonal hg hij hz k
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have he := h.rotate k l (e k) (e k) x y
  simp [first hkl,h.left (e l) (e k),h.diagonal hg hij hz k,hg k] at he
  exact he

omit h in
/-- The diagonal of the two-leg bidegree-(2,2) coefficient vanishes
by exchange. Separate invariance then kills the full coefficient. -/
theorem alternating [Finite ι] (hij : i ≠ j) (P : Vec ι → Vec ι → Vec ι → Vec ι → ℝ)
    (ha : ∀ x u y v, P x u y v = -P y v x u)
    (hp : ∀ y v, ∃ T : Form ι, Invariant g T ∧ ∀ x u, P x u y v = T x x u u) :
    ∀ x u y v, P x u y v = 0 := by
  have step (y v : Vec ι) (hz : P (e i) (e j) y v = 0) (x u : Vec ι) : P x u y v = 0 := by
    obtain ⟨T,ht,he⟩ := hp y v
    rw [he] at hz
    rw [he,ht.determined hg hij hz]
    rfl
  have hh : P (e i) (e j) (e i) (e j) = 0 := by linarith [ha (e i) (e j) (e i) (e j)]
  intro x u y v
  apply step y v _ x u
  rw [ha,step _ _ hh,neg_zero]


end GravityAction.Flat
