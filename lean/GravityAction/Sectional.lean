import GravityAction.Bianchi
import GravityAction.Rigidity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
Simple curvature squares in a four-frame. An annihilator of all simple
squares induces a four-linear alternating map. Projecting out the volume
tensor makes that map zero. This argument works with arbitrary real
vector-space values and also proves spanning using the quotient map.
-/
noncomputable section
namespace GravityAction.Sectional
open Axes Curvature Rotations Bianchi

def pair (x y : Biv) : Raw := fun i j => x i * y j

theorem pair_single (p q : Face) : pair (Pi.single p 1) (Pi.single q 1) = unit p q := by
  funext i j
  by_cases h : i = p <;> simp [pair,unit_apply,Pi.single_apply,h]

theorem swap (x y : Biv) : project (pair x y) = project (pair y x) := by
  have hs : sym (pair x y) = sym (pair y x) := by
    funext i j
    simp [pair,sym,mul_comm,add_comm]
  apply Subtype.ext
  change projectRaw _ = projectRaw _
  rw [projectRaw,projectRaw,hs]

theorem plucker (p u : Vec) : bianchi (pair (wedge p u) (wedge p u)) = 0 := by
  change ∑ i : Fin 3, wedge p u (r i) * wedge p u (s i) = 0
  rw [cyclic_sum 0]
  change (p 0*u 1-p 1*u 0)*(p 2*u 3-p 3*u 2) +
    (p 0*u 2-p 2*u 0)*(p 3*u 1-p 1*u 3) +
    (p 0*u 3-p 3*u 0)*(p 1*u 2-p 2*u 1) = 0
  ring

/-- Curvature symbol in the convention ∂ ↦ p of Lemma 11. -/
def K (p u : Vec) : Riem :=
  (-1/2 : ℝ) • project (pair (wedge p u) (wedge p u))

theorem K_val (p u : Vec) :
    (K p u).val = (-1/2 : ℝ) • pair (wedge p u) (wedge p u) := by
  have hs : sym (pair (wedge p u) (wedge p u)) = pair (wedge p u) (wedge p u) := by
    funext i j
    simp only [sym,pair]
    ring
  change (-1/2 : ℝ) • projectRaw _ = _
  rw [projectRaw,hs,plucker,zero_div,zero_smul,sub_zero]

theorem K_swap (p u : Vec) : K p u = K u p := by
  apply Subtype.ext
  rw [K_val,K_val]
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul,pair,wedge]
  ring

theorem sum_pairs : ∑ i, products.P (r i) (s i) = 0 := by
  have h : project vol = 0 := by
    have hs : sym vol = vol := by
      funext i j
      simp only [sym,vol_sym i j]
      ring
    have hb : bianchi vol = 3 := by simp [bianchi,vol,r,s]
    apply Subtype.ext
    change projectRaw vol = 0
    rw [projectRaw,hs,hb,div_self (by norm_num : (3:ℝ) ≠ 0),one_smul,sub_self]
  rw [vol_sum,map_sum] at h
  simp only [map_add,project_sym (s _) (r _),Finset.sum_add_distrib] at h
  exact diagonal_zero h

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
variable (f : Riem →ₗ[ℝ] Z)

def four (p u q v : Vec) : Z := f (project (pair (wedge p u) (wedge q v)))

theorem exchange (p u q v : Vec) : four f p u q v = four f q v p u := by
  rw [four, four, swap]

theorem neg_left (p u q v : Vec) : four f u p q v = -four f p u q v := by
  have he : pair (wedge u p) (wedge q v) = -pair (wedge p u) (wedge q v) := by
    funext i j
    simp only [pair,wedge,Pi.neg_apply]
    ring
  simp only [four,he,map_neg]

theorem neg_right (p u q v : Vec) : four f p u v q = -four f p u q v := by
  rw [exchange,neg_left,exchange]

theorem add_left (p u t q v : Vec) :
    four f p (u+t) q v = four f p u q v + four f p t q v := by
  have he : pair (wedge p (u+t)) (wedge q v) =
      pair (wedge p u) (wedge q v) + pair (wedge p t) (wedge q v) := by
    funext i j
    simp only [pair,wedge,Pi.add_apply]
    ring
  simp only [four,he,map_add]

theorem add_right (p u q v t : Vec) :
    four f p u q (v+t) = four f p u q v + four f p u q t := by
  rw [exchange,add_left,exchange f q v,exchange f q t]

variable {f} (h : ∀ p u, f (K p u) = 0)
include h

theorem repeated (p u v : Vec) : four f p u p v = 0 := by
  have hz (x : Vec) : four f p x p x = 0 := by
    have hh := h p x
    rw [K,map_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have he := hz (u+v)
  rw [add_left,add_right,add_right,hz,hz,zero_add,add_zero,exchange f p v] at he
  exact diagonal_zero he

theorem cycle (p u q v : Vec) : four f p u q v = four f p q v u := by
  have add (a b c d t : Vec) : four f (a+b) c d t = four f a c d t + four f b c d t := by
    rw [neg_left,add_left,neg_left f c a,neg_left f c b]
    abel
  have he := repeated h (p+v) u q
  rw [add,exchange f p u,exchange f v u,add,add,repeated h,repeated h,
    zero_add,add_zero,exchange f v q,exchange f p q,neg_right f p u,exchange f v u] at he
  exact neg_add_eq_zero.mp he

omit h in
theorem on_basis (x y : Face) :
    f (products.P x y) = four f (e (ends x).1) (e (ends x).2)
      (e (ends y).1) (e (ends y).2) := by
  rw [four,wedge_basis,wedge_basis,pair_single]
  rfl

theorem complements (i : Axis) : f (products.P (r i) (s i)) = 0 := by
  have he (j : Axis) :
      f (products.P (r j) (s j)) = f (products.P (r (j+1)) (s (j+1))) := by
    rw [on_basis,on_basis]
    have hj : j+1+1 = j+2 ∧ j+1+2 = j := by fin_cases j <;> decide
    simp only [ends,r,s,Bool.false_eq_true,↓reduceIte,hj.1,hj.2]
    exact cycle h _ _ _ _
  have hz := congrArg f sum_pairs
  rw [map_sum,map_zero,cyclic_sum i,show i+2 = i+1+1 by fin_cases i <;> decide,
    ← he (i+1), ← he i] at hz
  have hz' : (3:ℝ) • f (products.P (r i) (s i)) = 0 := by
    rwa [show (3:ℝ) = 2+1 by norm_num, add_smul, two_smul, one_smul]
  exact (smul_eq_zero.mp hz').resolve_left (by norm_num)

theorem product_zero (x y : Face) : f (products.P x y) = 0 := by
  by_cases hn : x.1 = y.1 ∧ x.2 ≠ y.2
  · rcases x with ⟨i,u⟩
    rcases y with ⟨j,v⟩
    change i = j ∧ u ≠ v at hn
    obtain ⟨rfl,ne⟩ := hn
    cases u <;> cases v
    · contradiction
    · exact complements h i
    · rw [products.sym]
      exact complements h i
    · contradiction
  have aux : ∀ a b : Face, ¬(a.1 = b.1 ∧ a.2 ≠ b.2) →
      (ends a).1 = (ends b).1 ∨ (ends a).1 = (ends b).2 ∨
      (ends a).2 = (ends b).1 ∨ (ends a).2 = (ends b).2 := by decide
  rw [on_basis]
  rcases aux x y hn with hn|hn|hn|hn
  · rw [hn,repeated h]
  · rw [hn,neg_right,repeated h,neg_zero]
  · rw [hn,neg_left,repeated h,neg_zero]
  · rw [hn,neg_left,neg_right,repeated h,neg_zero,neg_zero]

theorem determines : f = 0 := by
  apply LinearMap.ext
  intro T
  rw [← generate T]
  change f (∑ x, ∑ y, T.val x y • products.P x y) = 0
  simp [map_sum,map_smul,product_zero h]

omit h

/-- Curvature symbols of rank-one waves span the Bianchi kernel. -/
theorem spanning : Submodule.span ℝ (Set.range fun x : Vec × Vec => K x.1 x.2) = ⊤ := by
  let S := Submodule.span ℝ (Set.range fun x : Vec × Vec => K x.1 x.2)
  have he : S.mkQ = 0 := determines (fun p u =>
    (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨(p,u),rfl⟩))
  apply top_unique
  intro T _
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ T = 0
  rw [he, LinearMap.zero_apply]

theorem continuous_K : Continuous fun x : Vec × Vec => K x.1 x.2 := by
  have hp : Continuous fun x : Vec × Vec => pair (wedge x.1 x.2) (wedge x.1 x.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [pair,wedge]
    fun_prop
  exact (continuous_const (y := (-1/2 : ℝ))).smul (project.continuous_of_finiteDimensional.comp hp)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 850000 in
/-- The quadratic remainder of Theorem 8, with the wave symbol, symmetry
of its two factors, spanning, and continuity established internally. -/
theorem rigidity (Q : Riem →ₗ[ℝ] Riem →ₗ[ℝ] Vec →ₗ[ℝ] W)
    (hs : ∀ R S, Q R S = Q S R)
    (hd : ∀ R p u, Q R (K p u) p = 0) : Q = 0 := by
  apply Rigidity.quadraticRigidity (by simp [Vec,Coord]) K K_swap spanning Q hs _ hd
  intro z
  let eval : (Vec →ₗ[ℝ] W) →ₗ[ℝ] W := LinearMap.applyₗ z
  let F : Riem →ₗ[ℝ] Riem →L[ℝ] W := {
    toFun r := LinearMap.toContinuousLinearMap (eval.comp (Q r))
    map_add' r s := by ext t; simp
    map_smul' t r := by ext u; simp
  }
  have hc (i j : Fin 4) : Continuous fun x : Fin 4 → Vec => K (x i) (x j) :=
    by
      have hh : Continuous fun x : Fin 4 → Vec => (x i, x j) := by fun_prop
      exact continuous_K.comp hh
  exact (F.continuous_of_finiteDimensional.comp (hc 0 1)).clm_apply (hc 2 3)

end GravityAction.Sectional
