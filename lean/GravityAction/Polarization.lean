import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polarizations used in the gauge estimate, four-plane test and descent
    from bivectors to the algebraic curvature space. -/
namespace GravityAction.Polarization
open Submodule

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Pairing (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] ℝ

/-- The order-one coefficient in a gauge invariant slot is zero. -/
theorem firstJet (T : V →ₗ[ℝ] Pairing V)
    (sym : ∀ p y z, T p y z = T p z y) (gauge : ∀ p z, T p p z = 0)
    (p y z : V) : T p y z = 0 := by
  have skew (a b c : V) : T a b c + T b a c = 0 := by
    have hh := gauge (a+b) c
    simp only [map_add, LinearMap.add_apply, gauge, zero_add, add_zero] at hh
    rwa [add_comm]
  linear_combination
    (skew p y z - skew y z p + skew z p y +
      sym y z p + sym z y p + sym p y z) / 2

def OnPlane (B : Pairing V) (x y : V) : Prop :=
  ∀ s t : ℝ, B (s • x + t • y) (s • x + t • y) = 0

/-- The three independent coefficients of the binary quadratic restriction. -/
theorem restriction (B : Pairing V) (sym : ∀ x y, B x y = B y x)
    {x y : V} (h : OnPlane B x y) : B x x = 0 ∧ B y y = 0 ∧ B x y = 0 := by
  have h₁ : B x x = 0 := by simpa using h 1 0
  have h₂ : B y y = 0 := by simpa using h 0 1
  refine ⟨h₁,h₂,?_⟩
  have h₃ := h 1 1
  simp only [one_smul, map_add, LinearMap.add_apply, h₁, h₂, sym y x] at h₃
  linear_combination h₃ / 2

theorem spanFour {x y z u : V} (hs : span ℝ {x,y,z,u} = ⊤)
  {W : Type*} [AddCommGroup W] [Module ℝ W] (T : V →ₗ[ℝ] W)
    (hx : T x = 0) (hy : T y = 0) (hz : T z = 0) (hu : T u = 0) : T = 0 := by
  have le : span ℝ {x,y,z,u} ≤ LinearMap.ker T := by
    apply span_le.mpr
    intro a ha'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
    rcases ha' with rfl | rfl | rfl | rfl <;> assumption
  rw [hs] at le
  exact LinearMap.ext fun _ => le mem_top

/-- Four explicit two-planes suffice to determine a quadratic on a
    four-dimensional space. Spanning is enough for the chosen four vectors. -/
theorem fourPlanes (B : Pairing V) (sym : ∀ x y, B x y = B y x)
    (x y z u : V) (hs : span ℝ {x,y,z,u} = ⊤)
    (h₁ : OnPlane B x y) (h₂ : OnPlane B z u)
    (h₃ : OnPlane B (x+z) (y+u)) (h₄ : OnPlane B (x+u) (y+z)) : B = 0 := by
  obtain ⟨hxx,hyy,hxy⟩ := restriction B sym h₁
  obtain ⟨hzz,huu,hzu⟩ := restriction B sym h₂
  have cross (p q : V) (hp : B p p = 0) (hq : B q q = 0)
      (hsum : B (p+q) (p+q) = 0) : B p q = 0 := by
    simp only [map_add, LinearMap.add_apply, hp, hq, sym q p] at hsum
    linear_combination hsum / 2
  obtain ⟨ha,hb,_⟩ := restriction B sym h₃
  obtain ⟨hc,hd,_⟩ := restriction B sym h₄
  have hxz := cross x z hxx hzz ha
  have hyu := cross y u hyy huu hb
  have hxu := cross x u hxx huu hc
  have hyz := cross y z hyy hzz hd
  exact spanFour hs B (spanFour hs (B x) hxx hxy hxz hxu)
    (spanFour hs (B y) ((sym y x).trans hxy) hyy hyz hyu)
    (spanFour hs (B z) ((sym z x).trans hxz) ((sym z y).trans hyz) hzz hzu)
    (spanFour hs (B u) ((sym u x).trans hxu) ((sym u y).trans hyu) ((sym u z).trans hzu) huu)

/-- Polarization of T(vv,vv) at v=p+u and v=p−u fixes the factor three
    in the interlaced bivector contraction. Here x=pp, y=uu and z=pu. -/
theorem interlaced (T : Pairing V) (sym : ∀ x y, T x y = T y x)
    (x y z : V) (hx : T x x = 0) (hy : T y y = 0)
    (hp : T (x+y+(z+z)) (x+y+(z+z)) = 0)
    (hm : T (x+y-(z+z)) (x+y-(z+z)) = 0) :
    2 * T x y - 2 * T z z = 3 * T x y := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    hx, hy, sym y x] at hp hm
  linear_combination -(hp + hm) / 4

end GravityAction.Polarization
