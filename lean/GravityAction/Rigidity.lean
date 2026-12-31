import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FinCases

/-!
The four-dimensional trace classification ends with a quadratic curvature tensor.
A dependent frame can be varied in one slot with a nonzero coefficient in a
linear relation. The kernel condition gives the missing direction by continuity.
-/

namespace GravityAction.Rigidity

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At every configuration, killing the full input list forces the map to vanish
    when the list length equals the dimension. The map can itself depend on the list. -/
theorem annihilatesFrame {ι : Type*} [Fintype ι] [Nonempty ι]
    (dim : Fintype.card ι = Module.finrank ℝ V)
    (T : (ι → V) → V →ₗ[ℝ] W)
    (hc : ∀ z, Continuous fun x => T x z)
    (hk : ∀ x i, T x (x i) = 0)
    (x : ι → V) (z : V) : T x z = 0 := by
  classical
  by_cases h : LinearIndependent ℝ x
  · have hs : Submodule.span ℝ (Set.range x) ≤ LinearMap.ker (T x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hk x i
    exact hs (show z ∈ Submodule.span ℝ (Set.range x) by
      rw [h.span_eq_top_of_card_eq_finrank dim]
      exact Submodule.mem_top)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  let y (t : ℝ) (j : ι) := x j + if j = i then t • z else 0
  have cy : Continuous y := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · simp only [y, hj, ite_true]
      exact continuous_const.add (continuous_id.smul continuous_const)
    · simp only [y, hj, ite_false, add_zero]
      exact continuous_const
  have he : (fun t => T (y t) z) = fun _ => 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) ((hc z).comp cy) continuous_const
    intro t ht
    have ht' : t ≠ 0 := ht
    have hy : ∑ j, a j • y t j = a i • t • z := by
      simp only [y, smul_add, Finset.sum_add_distrib, ha, zero_add]
      simp [smul_ite]
    have hz : T (y t) (a i • t • z) = 0 := by
      rw [← hy, map_sum]
      simp [map_smul, hk]
    rw [map_smul, map_smul] at hz
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hi)).resolve_left ht'
  have h0 : y 0 = x := by ext j; simp [y]
  simpa only [h0] using congrFun he 0

/-- A symmetric quadratic curvature term with the principal divergence identity
    vanishes in dimension four. K(p,w) models the curvature of a rank-one wave.
    The geometric hypotheses are continuity, exchange, spanning and conservation. -/
theorem quadraticRigidity {R : Type*} [AddCommGroup R] [Module ℝ R]
    (dim : Module.finrank ℝ V = 4)
    (K : V → V → R) (swap : ∀ p u, K p u = K u p)
    (span : Submodule.span ℝ (Set.range fun x : V × V => K x.1 x.2) = ⊤)
    (Q : R →ₗ[ℝ] R →ₗ[ℝ] V →ₗ[ℝ] W)
    (sym : ∀ r s, Q r s = Q s r)
    (hc : ∀ z, Continuous fun x : Fin 4 → V => Q (K (x 0) (x 1)) (K (x 2) (x 3)) z)
    (div : ∀ r p u, Q r (K p u) p = 0) :
    Q = 0 := by
  let T (x : Fin 4 → V) := Q (K (x 0) (x 1)) (K (x 2) (x 3))
  have hk : ∀ x i, T x (x i) = 0 := by
    intro x i
    unfold T
    fin_cases i
    · rw [sym]; exact div _ _ _
    · rw [sym, swap (x 0)]; exact div _ _ _
    · exact div _ _ _
    · rw [swap (x 2)]; exact div _ _ _
  have kth : ∀ p u q v, Q (K p u) (K q v) = 0 := by
    intro p u q v
    apply LinearMap.ext
    intro z
    exact annihilatesFrame (by simp [dim]) T hc hk ![p,u,q,v] z
  have sp : ∀ r : R, r ∈ Submodule.span ℝ (Set.range fun x : V × V => K x.1 x.2) := by
    intro r
    rw [span]
    exact Submodule.mem_top
  suffices hs : Submodule.span ℝ (Set.range fun x : V × V => K x.1 x.2) ≤ LinearMap.ker Q by
    exact LinearMap.ext fun r => hs (sp r)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨p,u⟩, rfl⟩
  apply LinearMap.mem_ker.mpr
  have hs : Submodule.span ℝ (Set.range fun x : V × V => K x.1 x.2) ≤
      LinearMap.ker (Q (K p u)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨q,v⟩, rfl⟩
    exact kth p u q v
  exact LinearMap.ext fun r => hs (sp r)

end GravityAction.Rigidity
