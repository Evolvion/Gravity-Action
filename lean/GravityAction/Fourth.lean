import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The degree-six matrix symbol at a single tuple of momenta. Its entries
are symmetric forms on the covector space. In label order x,y,z,c,e,
transversality and the per-slot degree bounds give the diagonal tests of Section 6.
-/
namespace GravityAction.Fourth

open Submodule

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def Symmetric (B : Form V) : Prop := ∀ u v, B u v = B v u

def Kills (B : Form V) (x : V) : Prop := ∀ u, B u x = 0

variable {x y z c e : V}

structure Symbol (x y z c e : V) where
  coeff : ℕ → ℕ → ℕ → ℕ → ℕ → Form V
  symm : ∀ i j k l m, Symmetric (coeff i j k l m)
  bound : ∀ i j k l m, (2 < i ∨ 2 < j ∨ 2 < k ∨ 2 < l ∨ 2 < m) →
    coeff i j k l m = 0
  law : ∀ i j k l m w,
    (if i = 0 then 0 else coeff (i - 1) j k l m w x) +
    (if j = 0 then 0 else coeff i (j - 1) k l m w y) +
    (if k = 0 then 0 else coeff i j (k - 1) l m w z) +
    (if l = 0 then 0 else coeff i j k (l - 1) m w c) +
    (if m = 0 then 0 else coeff i j k l (m - 1) w e) = 0

variable (S : Symbol x y z c e)

/-- Extracting a coefficient of exponent three forces the exponent-two
matrix to kill the corresponding vector. -/
theorem Symbol.killX (j k l m : ℕ) : Kills (S.coeff 2 j k l m) x := by
  intro w
  have above : ∀ j k l m, S.coeff 3 j k l m = 0 := fun _ _ _ _ => S.bound _ _ _ _ _ (by simp)
  simpa [above] using S.law 3 j k l m w

theorem Symbol.killY (i k l m : ℕ) : Kills (S.coeff i 2 k l m) y := by
  intro w
  have above : ∀ i k l m, S.coeff i 3 k l m = 0 := fun _ _ _ _ => S.bound _ _ _ _ _ (by simp)
  simpa [above] using S.law i 3 k l m w

theorem Symbol.killZ (i j l m : ℕ) : Kills (S.coeff i j 2 l m) z := by
  intro w
  have above : ∀ i j l m, S.coeff i j 3 l m = 0 := fun _ _ _ _ => S.bound _ _ _ _ _ (by simp)
  simpa [above] using S.law i j 3 l m w

theorem Symbol.killC (i j k m : ℕ) : Kills (S.coeff i j k 2 m) c := by
  intro w
  have above : ∀ i j k m, S.coeff i j k 3 m = 0 := fun _ _ _ _ => S.bound _ _ _ _ _ (by simp)
  simpa [above] using S.law i j k 3 m w

theorem Symbol.killE (i j k l : ℕ) : Kills (S.coeff i j k l 2) e := by
  intro w
  have above : ∀ i j k l, S.coeff i j k l 3 = 0 := fun _ _ _ _ => S.bound _ _ _ _ _ (by simp)
  simpa [above] using S.law i j k l 3 w

/-- A second application of the coefficient identity gives the diagonal
at exponent one in that vector. -/
theorem Symbol.diagonalX (j k l m : ℕ) : S.coeff 1 j k l m x x = 0 := by
  have row : ∀ j k l m w, S.coeff 2 j k l m x w = 0 := fun j k l m w =>
    (S.symm _ _ _ _ _ _ _).trans (S.killX j k l m w)
  simpa [row] using S.law 2 j k l m x

theorem Symbol.diagonalY (i k l m : ℕ) : S.coeff i 1 k l m y y = 0 := by
  have row : ∀ i k l m w, S.coeff i 2 k l m y w = 0 := fun i k l m w =>
    (S.symm _ _ _ _ _ _ _).trans (S.killY i k l m w)
  simpa [row] using S.law i 2 k l m y

theorem Symbol.diagonalZ (i j l m : ℕ) : S.coeff i j 1 l m z z = 0 := by
  have row : ∀ i j l m w, S.coeff i j 2 l m z w = 0 := fun i j l m w =>
    (S.symm _ _ _ _ _ _ _).trans (S.killZ i j l m w)
  simpa [row] using S.law i j 2 l m z

theorem Symbol.diagonalC (i j k m : ℕ) : S.coeff i j k 1 m c c = 0 := by
  have row : ∀ i j k m w, S.coeff i j k 2 m c w = 0 := fun i j k m w =>
    (S.symm _ _ _ _ _ _ _).trans (S.killC i j k m w)
  simpa [row] using S.law i j k 2 m c

theorem Symbol.diagonalE (i j k l : ℕ) : S.coeff i j k l 1 e e = 0 := by
  have row : ∀ i j k l w, S.coeff i j k l 2 e w = 0 := fun i j k l w =>
    (S.symm _ _ _ _ _ _ _).trans (S.killE i j k l w)
  simpa [row] using S.law i j k l 2 e

theorem diagonal_polarization (B : Form V) (hs : Symmetric B) (hx : Kills B x)
    (hy : B y y = 0) (hz : B z z = 0) (a b d : ℝ)
    (hu : B (a • x + b • y + d • z) (a • x + b • y + d • z) = 0) :
    2 * b * d * B y z = 0 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hx _, hs x y, hs x z, hs z y, hy, hz] at hu
  linear_combination hu


/-- The two-dimensional quotient has three different zero directions.
Here x is the distinguished momentum, y,z,c are the three spanning lines. -/
theorem Symbol.restriction_zero {a : ℝ} (hc : c = a • x - y - z)
    {w : V} (hw : w ∈ span ℝ {x,y,z}) :
    S.coeff 2 1 1 1 1 w w = 0 := by
  have he : a • x + (-1 : ℝ) • y + (-1 : ℝ) • z = c := by
    simp [hc,sub_eq_add_neg]
  have hu := S.diagonalC 2 1 1 1
  have hd : S.coeff 2 1 1 1 1 (a • x + (-1 : ℝ) • y + (-1 : ℝ) • z)
      (a • x + (-1 : ℝ) • y + (-1 : ℝ) • z) = 0 := by rw [he]; exact hu
  have h := S.symm 2 1 1 1 1
  have hy := S.diagonalY 2 1 1 1
  have hz := S.diagonalZ 2 1 1 1
  have hm := diagonal_polarization _ h (S.killX 1 1 1 1) hy hz a (-1) (-1) hd
  norm_num at hm
  obtain ⟨s,r,hr,rfl⟩ := mem_span_insert.mp hw
  obtain ⟨b,d,rfl⟩ := mem_span_pair.mp hr
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    S.killX 1 1 1 1 _, h x y, h x z, h z y, hy, hz, hm, mul_zero,add_zero]

end GravityAction.Fourth
