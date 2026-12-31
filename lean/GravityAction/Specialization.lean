import GravityAction.Placement
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Extra comparison for the exact checks. A dependent triple can collapse
two projective directions. This file derives the missing identity from
a continuous family of fixed-tuple symbols. The exclusion of a fourth-order
defect in the main proof has no dependence on this module.
-/
noncomputable section
namespace GravityAction.Specialization
open Filter Topology Submodule Fourth Coefficients
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {x y z c e : V}

structure Family (x y z c e : V) where
  atPoint : ∀ u : V, Symbol x y z u e
  regular : ∀ v r s : V,
    ContinuousAt (fun t : ℝ => (atPoint (c+t • v)).coeff 2 1 1 1 1 r s) 0

/-- If the moving covector is in the span, the missing mixed entry
vanishes, including at a collapse of two directions. -/
theorem mixed (S : Family x y z c e) (hc : c ∈ span ℝ {x,y,z}) :
    (S.atPoint c).coeff 2 1 1 1 1 y z = 0 := by
  obtain ⟨a,r,hr,hc'⟩ := mem_span_insert.mp hc
  obtain ⟨b,d,rfl⟩ := mem_span_pair.mp hr
  let A (u : V) := (S.atPoint u).coeff 2 1 1 1 1
  let f := fun t : ℝ => A (c + t • (y + z)) y z
  have hf : ContinuousAt f 0 := S.regular _ _ _
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), f t = 0 := by
    have away (k : ℝ) : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), k+t ≠ 0 := by
      by_cases hk : k = 0
      · simpa [hk] using (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ)
      · exact (continuousAt_const.add continuousAt_id).continuousWithinAt.eventually
          (isOpen_ne.mem_nhds (show k+(0:ℝ) ≠ 0 by simpa))
    filter_upwards [away b, away d] with t hb hd
    let u := c + t • (y + z)
    have rep : a • x + (b+t) • y + (d+t) • z = u := by
      dsimp [u]; rw [hc']; simp only [add_smul, smul_add]; abel
    have hh := diagonal_polarization ((S.atPoint u).coeff 2 1 1 1 1)
      ((S.atPoint u).symm _ _ _ _ _) ((S.atPoint u).killX 1 1 1 1) ((S.atPoint u).diagonalY 2 1 1 1)
      ((S.atPoint u).diagonalZ 2 1 1 1) a (b+t) (d+t) (by rw [rep]; exact (S.atPoint u).diagonalC 2 1 1 1)
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hb) hd)
  have he : f 0 = 0 := tendsto_nhds_unique hf.continuousWithinAt (tendsto_const_nhds.congr' (ht.mono fun _ eq => eq.symm))
  change A c y z = 0
  simpa only [f, zero_smul, add_zero] using he

theorem restriction (S : Family x y z c e)
    (hc : c ∈ span ℝ {x,y,z}) {w : V} (hw : w ∈ span ℝ {x,y,z}) :
    (S.atPoint c).coeff 2 1 1 1 1 w w = 0 := by
  obtain ⟨a,r,hr,rfl⟩ := mem_span_insert.mp hw
  obtain ⟨b,d,rfl⟩ := mem_span_pair.mp hr
  have h := (S.atPoint c).symm 2 1 1 1 1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    (S.atPoint c).killX 1 1 1 1 _, h x y, h x z, h z y,
    (S.atPoint c).diagonalY 2 1 1 1,(S.atPoint c).diagonalZ 2 1 1 1, mixed S hc,
    mul_zero,add_zero]

/-- With only two nonzero components in the split, the coefficient
annihilates their span, so one may test against an arbitrary vector. -/
theorem shared_kernel (S : Family x y z c e) {a : ℝ} (hc : c = a • x - y) (r : V) :
    (S.atPoint c).coeff 2 1 1 1 1 y r = 0 := by
  let F := fun u => (S.atPoint u).coeff 2 1 1 1 1
  let g (t : ℝ) := -2 * F (c + t • r) y r + t * F (c + t • r) r r
  have hg : ContinuousAt g 0 :=
    (continuousAt_const.mul (S.regular r y r)).add
      (continuousAt_id.mul (S.regular r r r))
  have hz : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), g t = 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    let u := c + t • r
    have hu := (S.atPoint u).diagonalC 2 1 1 1
    have he : (S.atPoint u).coeff 2 1 1 1 1 (a • x - y + t • r) (a • x - y + t • r) = 0 :=
      by simpa only [←hc] using hu
    have h := (S.atPoint u).symm 2 1 1 1 1
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, (S.atPoint u).killX 1 1 1 1 _, h x y, h x r, h r y,
      (S.atPoint u).diagonalY 2 1 1 1] at he
    have ht' : t ≠ 0 := ht
    refine (mul_eq_zero.mp (show t * g t = 0 from ?_)).resolve_left ht'
    change t * (-2 * ((S.atPoint u).coeff 2 1 1 1 1 y r) + t * ((S.atPoint u).coeff 2 1 1 1 1 r r)) = 0
    linear_combination he
  have hv : g 0 = 0 := tendsto_nhds_unique hg.continuousWithinAt
    (tendsto_const_nhds.congr' (hz.mono fun _ eq => eq.symm))
  change F c y r = 0
  simpa [g] using hv

/- The fixed tuple (e₁+e₂,e₁,e₂,e₃,e₄). In scale order (s,x,y,u,v)
the output matrix is s²xy (a hᵀ + h aᵀ) with
a = (u,−u,y−x,0) and h = (0,0,v,−u). The six terms below are its
actual monomials, in the same normalization as the exact checks. -/
abbrev Vector := Fin 4 → ℝ
abbrev Scale := Fin 5 → ℝ

def powers : Fin 6 → Fin 5 → ℕ :=
  ![![2,1,1,1,1], ![2,1,1,2,0], ![2,1,2,0,1],
    ![2,2,1,0,1], ![2,1,2,1,0], ![2,2,1,1,0]]

def pair (f g : Vector →ₗ[ℝ] ℝ) : Form Vector :=
  LinearMap.mk₂ ℝ (fun r t => f r * g t + g r * f t)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul,smul_eq_mul]; ring)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul,smul_eq_mul]; ring)

def block (j : Fin 6) : Form Vector :=
  let v : Fin 4 → Vector →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  ![pair (v 0-v 1) (v 2), -pair (v 0-v 1) (v 3), pair (v 2) (v 2),
    -pair (v 2) (v 2), -pair (v 2) (v 3), pair (v 2) (v 3)] j

def weighted (z : Scale) : Vector := ![z 0+z 1,z 0+z 2,z 3,z 4]

def exampleValue (z : Scale) (r t : Vector) :=
  ∑ j : Fin 6, (∏ k : Fin 5, z k ^ powers j k) * block j r t

theorem example_degree :
    (∀ j, (∑ k, powers j k) = 6 ∧ ∀ k, powers j k ≤ 2) ∧
    (∀ j, powers j = ![2,1,1,1,1] ↔ j = 0) := by
  constructor
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide

theorem example_symmetric (j : Fin 6) : Symmetric (block j) := by
  intro r t
  fin_cases j <;> simp [block,pair] <;> ring

set_option maxHeartbeats 600000 in
theorem example_transverse (z : Scale) (w : Vector) :
    exampleValue z w (weighted z) = 0 := by
  simp [exampleValue,weighted,block,pair,powers,Fin.sum_univ_succ,Fin.prod_univ_succ]
  ring

/-- The distinguished coefficient violates the desired restriction at
this tuple. The family hypothesis in the comparison above is essential. -/
theorem exceptional : block 0 ![1,0,1,0] ![1,0,1,0] = 2 := by
  norm_num [block,pair]

open Placement MvPolynomial

/-- Two placements for the dependent split, with the transverse background
labels interchanged. The coefficients with four cubic powers are unchanged
by that reordering. -/
theorem dependent_placements {p b d w v : V} (hp : p = b + c)
    (hw : w ∈ span ℝ {p,b,d}) (hv : v ∈ span ℝ {-p,b,e})
    (R : ∀ u, Raw p b d u e) (S : ∀ u, Raw (-p) b e u d)
    (hr : ∀ a g j : V, ContinuousAt (fun t : ℝ =>
      ((R (c+t • a)).Y g j).coeff leading) 0)
    (hs : ∀ a g j : V, ContinuousAt (fun t : ℝ =>
      ((S (c+t • a)).Y g j).coeff leading) 0)
    (A : Shift ((R c).Y w w)) (B : Shift ((S c).Y v v))
    (σ : Equiv.Perm (Fin 4)) (Q : Scalar) {det : ℝ} (hd : det ≠ 0)
    (h : ∀ t : Fin 4 → ℝ, (∀ i, t i ≠ 0) →
      eval t (rename σ B.value - A.value) = det * (∏ i, t i ^ 3) * eval t Q) :
    eval 0 Q = 0 := by
  have hc : c ∈ span ℝ {p,b,d} := mem_span_triple.mpr ⟨1,-1,0,by simp [hp,add_comm b]⟩
  have hc' : c ∈ span ℝ {-p,b,e} := mem_span_triple.mpr ⟨-1,-1,0,by simp [hp,add_comm b]⟩
  let X : Family p b d c e := ⟨fun u => (R u).symbol,hr⟩
  let Y : Family (-p) b e c d := ⟨fun u => (S u).symbol,hs⟩
  have hσ : (rename σ B.value).coeff target = B.value.coeff target := by
    have he : Finsupp.embDomain σ.toEmbedding target = target := by
      ext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact Finsupp.embDomain_apply_self σ.toEmbedding target j
    have h' := coeff_rename_embDomain σ.toEmbedding B.value target
    rw [he] at h'
    exact h'
  apply factor hd h
  change lcoeff ℝ target (rename σ B.value - A.value) = 0
  rw [map_sub]
  change (rename σ B.value).coeff target - A.value.coeff target = 0
  rw [hσ,B.extract,A.extract]
  exact sub_eq_zero.mpr ((restriction Y hc' hv).trans (restriction X hc hw).symm)

end GravityAction.Specialization
