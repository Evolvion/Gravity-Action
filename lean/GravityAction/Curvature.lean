import GravityAction.Axes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Real algebraic curvature tensors in dimension four. Use contravariant
bivector coordinates in the order (01,23), (02,31), (03,12).
The Bianchi identity on a symmetric bivector matrix is one scalar equation.
-/
noncomputable section
namespace GravityAction.Curvature
open Axes Finset Submodule

abbrev Raw := Face → Face → ℝ
abbrev Biv := Face → ℝ

def bianchi (T : Raw) : ℝ := ∑ i, T (r i) (s i)

def space : Submodule ℝ Raw where
  carrier := {T | (∀ x y, T x y = T y x) ∧ bianchi T = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp [bianchi]⟩
  add_mem' := by
    rintro T U ⟨ht,bt⟩ ⟨hu,bu⟩
    refine ⟨fun x y => by simp only [Pi.add_apply,ht x y, hu x y], ?_⟩
    simpa [bianchi, sum_add_distrib] using congrArg₂ (· + ·) bt bu
  smul_mem' := by
    rintro t T ⟨ht,bt⟩
    refine ⟨fun x y => by simp only [Pi.smul_apply,ht x y], ?_⟩
    simpa [bianchi, mul_sum] using congrArg (t * ·) bt

abbrev Riem := ↥space

/-- Symmetric bivector matrix of the alternating four-vector. -/
def vol : Raw := fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then 1 else 0

def sym (T : Raw) : Raw := fun x y => (T x y + T y x) / 2

def projectRaw (T : Raw) : Raw := sym T - (bianchi (sym T) / 3) • vol

theorem vol_sym (x y : Face) : vol x y = vol y x := by
  simp [vol, eq_comm]

theorem project_mem (T : Raw) : projectRaw T ∈ space := by
  constructor
  · intro x y
    simp only [projectRaw, Pi.sub_apply, Pi.smul_apply, vol_sym x y]
    rw [show sym T x y = sym T y x by simp [sym, add_comm]]
  · have hv (i : Axis) : vol (r i) (s i) = 1 := by simp [vol,r,s]
    simp only [projectRaw, bianchi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv, mul_one,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring

theorem sym_add (T U : Raw) : sym (T+U) = sym T + sym U := by
  funext x y
  simp only [sym, Pi.add_apply]
  ring

theorem sym_smul (t : ℝ) (T : Raw) : sym (t • T) = t • sym T := by
  funext x y
  simp only [sym, Pi.smul_apply, smul_eq_mul]
  ring

def project : Raw →ₗ[ℝ] Riem where
  toFun T := ⟨projectRaw T, project_mem T⟩
  map_add' T U := by
    apply Subtype.ext
    have hb (A B : Raw) : bianchi (A+B) = bianchi A + bianchi B := by
      simp [bianchi, sum_add_distrib]
    change projectRaw (T+U) = projectRaw T + projectRaw U
    simp only [projectRaw, sym_add, hb, add_div, add_smul]
    abel
  map_smul' t T := by
    apply Subtype.ext
    have hb (A : Raw) : bianchi (t • A) = t * bianchi A := by
      simp [bianchi, mul_sum]
    change projectRaw (t • T) = t • projectRaw T
    simp only [projectRaw, sym_smul, hb, smul_sub, smul_smul, mul_div_assoc]

theorem project_id (T : Riem) : project T.val = T := by
  have hs : sym T.val = T.val := by
    funext x y
    unfold sym
    rw [T.property.1 x y]
    ring
  apply Subtype.ext
  change projectRaw T.val = T.val
  rw [projectRaw, hs, T.property.2, zero_div, zero_smul, sub_zero]

def unit (x y : Face) : Raw := Pi.single x (Pi.single y 1)

theorem unit_apply (x y i j : Face) :
    unit x y i j = if i = x ∧ j = y then 1 else 0 := by
  by_cases h : i = x <;> simp [unit,Pi.single_apply,h]

theorem project_sym (x y : Face) : project (unit x y) = project (unit y x) := by
  have hs : sym (unit x y) = sym (unit y x) := by
    funext i j
    simp [sym,unit_apply,and_comm,add_comm]
  apply Subtype.ext
  change projectRaw (unit x y) = projectRaw (unit y x)
  rw [projectRaw, projectRaw, hs]

/-- Every actual Bianchi tensor is a sum of the projected products.
No bound on any orbit dimension is used. -/
theorem generate (T : Riem) :
    ∑ x, ∑ y, T.val x y • project (unit x y) = T := by
  have he : ∑ x, ∑ y, T.val x y • unit x y = T.val := by
    funext i j
    simp [Finset.sum_apply, unit_apply, ite_and]
  calc
    _ = project (∑ x, ∑ y, T.val x y • unit x y) := by simp only [map_sum, map_smul]
    _ = T := by rw [he, project_id]

def products : Products Riem where
  P x y := project (unit x y)
  sym := project_sym
  gen := by
    apply top_unique
    intro T _
    rw [← generate T]
    exact Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (subset_span ⟨(x,y),rfl⟩)

end GravityAction.Curvature
