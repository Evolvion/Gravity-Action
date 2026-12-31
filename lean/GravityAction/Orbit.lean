import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
Contraction rank and the polar identity for horizontal forms linear in curvature.
The block decomposition and tangent dimensions are hypotheses of the last result.
-/
namespace GravityAction.Orbit
open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Evaluation with the five remaining vectors fixed. -/
def testFive (v : Fin 5 → V) : (V [⋀^Fin 5]→ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A nonzero six-form has contraction rank at least six. -/
theorem sixRank [FiniteDimensional ℝ V] (f : V [⋀^Fin 6]→ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    6 ≤ finrank ℝ (LinearMap.range f.curryLeft) := by
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (AlternatingMap.ext h)
  let b := fun i => f.curryLeft (v i)
  have hi : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    let e := Equiv.swap (0 : Fin 6) i
    let y := fun j : Fin 5 => v (e j.succ)
    have hne : testFive y (b i) ≠ 0 := by
      change f (Matrix.vecCons (v i) y) ≠ 0
      have hs : Matrix.vecCons (v i) y = v ∘ e := by
        funext j
        cases j using Fin.cases with
        | zero => simp [e]
        | succ k => simp [y]
      rw [hs]
      by_cases h : 0 = i
      · simpa [e, ← h] using hv
      · rw [show e = Equiv.swap 0 i from rfl, f.map_swap v h]
        exact neg_ne_zero.mpr hv
    have hz : ∀ j, j ≠ i → testFive y (b j) = 0 := by
      intro j hj
      change f (Matrix.vecCons (v j) y) = 0
      have hp : e.symm j ≠ 0 := by
        intro h
        have h' := congrArg e h
        exact hj (by simpa [e] using h')
      obtain ⟨k,hk⟩ := Fin.exists_succ_eq_of_ne_zero hp
      exact f.map_eq_zero_of_eq _ (i := 0) (j := k.succ)
        (by change v j = v (e k.succ); rw [hk]; simp) (Fin.succ_ne_zero k).symm
    have ht := congrArg (testFive y) ha
    rw [map_sum, map_zero, Finset.sum_eq_single i] at ht
    · rw [map_smul, smul_eq_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_right hne
    · intro j _ hj
      rw [map_smul, hz j hj, smul_zero]
    · simp
  have inc : Submodule.span ℝ (Set.range b) ≤ LinearMap.range f.curryLeft := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨v i,rfl⟩
  have h := Submodule.finrank_mono inc
  rwa [finrank_span_eq_card hi, Fintype.card_fin] at h

/-- The orbit and any other known kernel directions leave fewer than six
    independent arguments. This also applies to the ten-dimensional Weyl space. -/
theorem sixZero [FiniteDimensional ℝ V] (f : V [⋀^Fin 6]→ₗ[ℝ] ℝ)
    (S : Submodule ℝ V) (hs : S ≤ LinearMap.ker f.curryLeft)
    (hd : finrank ℝ V < finrank ℝ S + 6) : f = 0 := by
  by_contra hf
  have := sixRank f hf
  have := Submodule.finrank_mono hs
  have := f.curryLeft.finrank_range_add_finrank_ker
  omega

abbrev Pencil (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] (V [⋀^Fin 6]→ₗ[ℝ] ℝ)

/-- Infinitesimal horizontality, with an arbitrary set of generators. -/
def Horizontal (L : Pencil V) (G : Set (Module.End ℝ V)) : Prop :=
  ∀ M ∈ G, ∀ x, (L x).curryLeft (M x) = 0

/-- Polarizing once exchanges the point and the orbit argument. -/
theorem exchange (L : Pencil V) (G : Set (Module.End ℝ V)) (h : Horizontal L G)
    {M : Module.End ℝ V} (hm : M ∈ G) (x y : V) :
    (L x).curryLeft (M y) + (L y).curryLeft (M x) = 0 := by
  have hh := h M hm (x + y)
  rw [map_add, map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply,
      map_add, map_add, h M hm x, h M hm y, zero_add, add_zero] at hh
  exact hh

def directions (G : Set (Module.End ℝ V)) (A : Submodule ℝ V) : Submodule ℝ V :=
  Submodule.span ℝ {z | ∃ M ∈ G, ∃ y ∈ A, M y = z}

/-- Generators killing B sweep out A on inputs in A. -/
def separates (G : Set (Module.End ℝ V)) (A B : Submodule ℝ V) : Prop :=
  A ≤ directions {M ∈ G | B ≤ LinearMap.ker M} A

theorem separateOne (L : Pencil V) (G : Set (Module.End ℝ V)) (h : Horizontal L G)
    {A B : Submodule ℝ V} (hs : separates G A B) {x : V} (hx : x ∈ B) :
    A ≤ LinearMap.ker (L x).curryLeft := by
  apply le_trans hs
  apply Submodule.span_le.mpr
  rintro _ ⟨M,⟨hm,hk⟩,y,_,rfl⟩
  have he := exchange L G h hm x y
  rw [LinearMap.mem_ker.mp (hk hx), map_zero, add_zero] at he
  exact he

theorem separateBoth (L : Pencil V) (G : Set (Module.End ℝ V)) (h : Horizontal L G)
    {A B : Submodule ℝ V} (hA : A ≤ directions G A)
    (hB : ∀ M ∈ G, ∀ x ∈ B, M x ∈ B)
    (hs : separates G A B ∨ separates G B A) {x : V} (hx : x ∈ B) :
    A ≤ LinearMap.ker (L x).curryLeft := by
  rcases hs with h₁ | h₂
  · exact separateOne L G h h₁ hx
  apply le_trans hA
  apply Submodule.span_le.mpr
  rintro _ ⟨M,hm,y,hy,rfl⟩
  have he := exchange L G h hm x y
  have hyx := separateOne L G h h₂ hy (hB M hm x hx)
  rw [LinearMap.mem_ker.mp hyx, add_zero] at he
  exact he

variable {ι : Type*}

/-- Other nonscalar summands and the infinitesimal orbit at x. -/
def excluded (G : Set (Module.End ℝ V)) (A : ι → Submodule ℝ V)
    (s i : ι) (x : V) : Submodule ℝ V :=
  Submodule.span ℝ {z | (∃ j, j ≠ s ∧ j ≠ i ∧ z ∈ A j) ∨ ∃ M ∈ G, M x = z}

/-- There is no horizontal six-form linear in the point, provided each pair of
blocks can be separated as above and the orbit dimension bound holds on a
spanning set. One block s is allowed to be trivial. -/
theorem noLinearSix [FiniteDimensional ℝ V]
    (L : Pencil V) (G : Set (Module.End ℝ V)) (h : Horizontal L G)
    (A : ι → Submodule ℝ V) (s : ι)
    (move : ∀ j, j ≠ s → A j ≤ directions G (A j))
    (stable : ∀ i, ∀ M ∈ G, ∀ x ∈ A i, M x ∈ A i)
    (sep : ∀ j i, j ≠ s → j ≠ i →
      separates G (A j) (A i) ∨ separates G (A i) (A j))
    (cover : Submodule.span ℝ {x | ∃ i, x ∈ A i ∧
      finrank ℝ V < finrank ℝ (excluded G A s i x) + 6} = ⊤) : L = 0 := by
  suffices hh : (⊤ : Submodule ℝ V) ≤ LinearMap.ker L by
    exact LinearMap.ext fun _ => hh Submodule.mem_top
  rw [← cover]
  apply Submodule.span_le.mpr
  rintro x ⟨i,hx,hd⟩
  apply LinearMap.mem_ker.mpr
  apply sixZero _ _ _ hd
  apply Submodule.span_le.mpr
  rintro z (⟨j,hjs,hji,hz⟩ | ⟨M,hm,rfl⟩)
  · exact separateBoth L G h (move j hjs) (stable i) (sep j i hjs hji) hx hz
  · exact h M hm x

end GravityAction.Orbit
