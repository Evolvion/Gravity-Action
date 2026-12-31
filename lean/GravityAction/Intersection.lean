import GravityAction.Planes
import GravityAction.Placement
import GravityAction.Rotations
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The shared line in Section 6. In a hyperplane with normal n, intersect
each of three background planes, rescale the lines to sum to p and
normalize all partners. The same three lines work for both placements.
All tests below are at a single tuple.
-/
noncomputable section
namespace GravityAction.Intersection
open Rotations Curvature Submodule Module

abbrev Column (R : Type) := Coord → R

def frame {R : Type} (a b c d : Column R) : Matrix Coord Coord R := Matrix.of ![a,b,c,d]

def vol {R : Type} [CommRing R] (a b c d : Column R) := (frame a b c d).det

def basis (b c w v : Vec) : Prop := span ℝ {b,c,w,v} = ⊤

theorem basis_iff {b c w v : Vec} :
    basis b c w v ↔ LinearIndependent ℝ (frame b c w v).row := by
  have he : Set.range (frame b c w v).row = {b,c,w,v} := by
    change Set.range ![b,c,w,v] = _
    ext a
    simp [Matrix.range_cons]
    tauto
  have hc : Fintype.card Coord = finrank ℝ Vec := by simp [Vec,Coord]
  constructor
  · intro hb
    exact linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [he,hb.symm]) hc
  · intro hl
    unfold basis
    rw [← he]
    exact hl.span_eq_top_of_card_eq_finrank hc

theorem basis.det {b c w v : Vec} (h : basis b c w v) : (frame b c w v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
  exact basis_iff.mp h


theorem basis_of_vol {a b c d : Vec} (h : vol a b c d ≠ 0) : basis a b c d := by
  apply basis_iff.mpr
  rw [Matrix.linearIndependent_rows_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact h

theorem update_last (a b c u : Vec) :
    (frame a b c 0).updateRow 3 u = frame a b c u := by
  ext i j
  fin_cases i <;> rfl

def normal (a b c : Vec) : Vec →ₗ[ℝ] ℝ where
  toFun := vol a b c
  map_add' u v := by
    simpa only [vol,update_last] using Matrix.det_updateRow_add (frame a b c 0) 3 u v
  map_smul' t v := by
    simpa only [vol,update_last,smul_eq_mul,RingHom.id_apply] using Matrix.det_updateRow_smul (frame a b c 0) 3 t v

theorem normal_first (a b c : Vec) : normal a b c a = 0 :=
  Matrix.det_zero_of_row_eq (M := frame a b c a) (show (0:Coord) ≠ 3 by decide) rfl

theorem normal_second (a b c : Vec) : normal a b c b = 0 :=
  Matrix.det_zero_of_row_eq (M := frame a b c b) (show (1:Coord) ≠ 3 by decide) rfl

theorem normal_third (a b c : Vec) : normal a b c c = 0 :=
  Matrix.det_zero_of_row_eq (M := frame a b c c) (show (2:Coord) ≠ 3 by decide) rfl

theorem in_triple {b c d e : Vec} {n : Vec →ₗ[ℝ] ℝ} (h : basis b c d e)
    (hb : n b = 0) (hc : n c = 0) (hd : n d = 0) (he : n e ≠ 0)
    {x : Vec} (hx : n x = 0) : x ∈ span ℝ {b,c,d} := by
  have ht : x ∈ span ℝ {b,c,d,e} := by rw [h]; exact mem_top
  obtain ⟨r,y,hy,rfl⟩ := mem_span_insert.mp ht
  obtain ⟨s,t,u,rfl⟩ := mem_span_triple.mp hy
  simp only [map_add,map_smul,smul_eq_mul,hb,hc,hd,mul_zero,add_zero,zero_add] at hx
  have hu := (mul_eq_zero.mp hx).resolve_right he
  exact mem_span_triple.mpr ⟨r,s,t,by simp [hu,add_assoc]⟩

/-- An intersection vector, polynomial in the moving frame. -/
def cut {R : Type} [CommRing R] (x y w a b : Column R) : Column R :=
  vol x y w b • a - vol x y w a • b

theorem cut_mem (x y w a b : Vec) : cut x y w a b ∈ span ℝ {a,b} :=
  mem_span_pair.mpr ⟨vol x y w b, -vol x y w a, by simp [cut,sub_eq_add_neg]⟩

theorem cut_normal (x y w a b : Vec) : normal x y w (cut x y w a b) = 0 := by
  unfold cut
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change vol x y w b * vol x y w a - vol x y w a * vol x y w b = 0
  ring

/-- The three factors test that p avoids the three coordinate planes. -/
def minors {R : Type} [CommRing R] (b c d e p : Column R) : R :=
  vol c d e p * vol b d e p * vol b c e p

theorem split {p b c d e : Vec} (hp : p ∈ span ℝ {b,c,d}) (h : minors b c d e p ≠ 0) :
    ∃ r s t : ℝ, r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ p = r • b + s • c + t • d := by
  obtain ⟨r,s,t,rfl⟩ := mem_span_triple.mp hp
  obtain ⟨hbc,hd⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hb,hc⟩ := mul_ne_zero_iff.mp hbc
  refine ⟨r,s,t,?_,?_,?_,rfl⟩
  · intro hr
    apply hb
    change normal c d e _ = 0
    simp [hr,normal_first,normal_second]
  · intro hs
    apply hc
    change normal b d e _ = 0
    simp [hs,normal_first,normal_second]
  · intro ht
    apply hd
    change normal b c e _ = 0
    simp [ht,normal_first,normal_second]

theorem basis.scale {b c d e : Vec} (h : basis b c d e) {r s t : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) : basis (r • b) (s • c) (t • d) e := by
  unfold basis at *
  apply top_unique
  rw [← h]
  apply span_le.mpr
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact (smul_mem_iff _ hr).mp (subset_span (by simp))
  · exact (smul_mem_iff _ hs).mp (subset_span (by simp))
  · exact (smul_mem_iff _ ht).mp (subset_span (by simp))
  · exact subset_span (by simp)

/-- Coordinates of a new pair with the same oriented area. -/
def Oriented (x y u v : Vec) : Prop :=
  ∃ r s : Planes.Pair, Planes.det r s = 1 ∧ r.1 • x + r.2 • y = u ∧ s.1 • x + s.2 • y = v

theorem Oriented.wedge_eq {x y u v : Vec} (h : Oriented x y u v) : wedge u v = wedge x y := by
  obtain ⟨r,s,he,rfl,rfl⟩ := h
  funext j
  unfold Planes.det at he
  simp only [wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (x (ends j).1 * y (ends j).2 - x (ends j).2 * y (ends j).1) * he

theorem Oriented.self (x y : Vec) : Oriented x y x y :=
  ⟨(1,0),(0,1),by simp [Planes.det],by simp,by simp⟩

theorem Oriented.scale {x y u v : Vec} (h : Oriented x y u v) {t : ℝ} (ht : t ≠ 0) :
    Oriented x y (t • u) (t⁻¹ • v) := by
  obtain ⟨r,s,he,rfl,rfl⟩ := h
  refine ⟨t • r,t⁻¹ • s,?_,?_,?_⟩
  · simp only [Planes.det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he ⊢
    field_simp
    exact he
  · simp [smul_add,mul_smul]
  · simp [smul_add,mul_smul]

theorem normalize {d e r : Vec} (h : r ∈ span ℝ {d,e}) (hn : r ≠ 0) :
    ∃ s, Oriented d e r s := by
  obtain ⟨a,b,rfl⟩ := mem_span_pair.mp h
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro hb; simp [ha,hb] at hn
    exact ⟨_,(a,b),(-b⁻¹,0),by simp [Planes.det,hb],rfl,rfl⟩
  · exact ⟨_,(a,b),(0,a⁻¹),by simp [Planes.det,ha],rfl,rfl⟩

/-- Replace the last of the three spanning lines by their sum. -/
theorem sum_span {p b c d x : Vec} (hp : p = b + c + d) (hx : x ∈ span ℝ {b,c,d}) :
    x ∈ span ℝ {p,b,c} ∧ x ∈ span ℝ {-p,b,c} := by
  obtain ⟨r,s,t,rfl⟩ := mem_span_triple.mp hx
  constructor
  · exact mem_span_triple.mpr ⟨t,r-t,s-t,by rw [hp]; simp only [smul_add,sub_smul]; abel⟩
  · exact mem_span_triple.mpr ⟨-t,r-t,s-t,by
      rw [hp]
      simp only [neg_smul,smul_neg,smul_add,sub_smul]
      abel⟩

/-- Conditions for a single point on the fixed plane spanned by x and y. -/
def test {R : Type} [CommRing R] (x y w e b c d p : Column R) : R :=
  vol x y w e * vol b c d e * minors b c d e p

/-- The selected momenta represent the prescribed bivectors. No hypothesis
is made about the relative magnitudes of their three coefficients. -/
theorem configuration {x y w e b₀ b₁ c₀ c₁ d₀ d₁ p v : Vec}
    (hp : p ∈ span ℝ {x,y}) (hv : v ∈ span ℝ {x,y})
    (h : test x y w e (cut x y w b₀ b₁) (cut x y w c₀ c₁) (cut x y w d₀ d₁) p ≠ 0) :
    ∃ b c d r s t : Vec, p = b + c + d ∧ Oriented b₀ b₁ b r ∧
      Oriented c₀ c₁ c s ∧ Oriented d₀ d₁ d t ∧
      vol b c d e ≠ 0 ∧ w ∈ span ℝ {p,b,c} ∧ v ∈ span ℝ {-p,b,c} := by
  let B := cut x y w b₀ b₁
  let C := cut x y w c₀ c₁
  let D := cut x y w d₀ d₁
  obtain ⟨ht,hm⟩ := mul_ne_zero_iff.mp h
  obtain ⟨he,h₀⟩ := mul_ne_zero_iff.mp ht
  have hn : normal x y w e ≠ 0 := he
  have hb : normal x y w B = 0 := cut_normal ..
  have hc : normal x y w C = 0 := cut_normal ..
  have hd : normal x y w D = 0 := cut_normal ..
  have ker : ∀ a ∈ span ℝ {x,y}, normal x y w a = 0 := by
    intro a ha
    obtain ⟨i,j,rfl⟩ := mem_span_pair.mp ha
    simp [normal_first,normal_second]
  have hbase : basis B C D e := basis_of_vol h₀
  obtain ⟨α,β,γ,ha,hh,hg,hs⟩ :=
    split (in_triple hbase hb hc hd hn (ker p hp)) hm
  have hnew := hbase.scale ha hh hg
  have hi := basis_iff.mp hnew
  obtain ⟨r,hr⟩ := normalize (smul_mem _ α (cut_mem x y w b₀ b₁))
    (show α • B ≠ 0 from hi.ne_zero (0:Coord))
  obtain ⟨s,hS⟩ := normalize (smul_mem _ β (cut_mem x y w c₀ c₁))
    (show β • C ≠ 0 from hi.ne_zero (1:Coord))
  obtain ⟨t,ht⟩ := normalize (smul_mem _ γ (cut_mem x y w d₀ d₁))
    (show γ • D ≠ 0 from hi.ne_zero (2:Coord))
  have stay : ∀ u : Vec, normal x y w u = 0 → u ∈ span ℝ {α • B, β • C, γ • D} := by
    intro u hu
    exact in_triple hnew (by simp [hb]) (by simp [hc]) (by simp [hd]) hn hu
  exact ⟨_,_,_,r,s,t,hs,hr,hS,ht,hnew.det,
    (sum_span hs (stay w (normal_third ..))).1,(sum_span hs (stay v (ker v hv))).2⟩

open Coefficients Placement MvPolynomial

/-- Input to the comparison from the metric symbol. The relabeling sign
belongs to the alternating quotient. All powers of the shifted leg are
allowed in both placements. -/
structure Comparison (p b c d e w v : Vec) (sign : ℝ) (F : Fourth.Form Vec) where
  left : Raw p b c d e
  right : Raw (-p) b c d e
  first : Shift (left.Y w w)
  second : Shift (right.Y v v)
  agree : ∀ t : Coord → ℝ, (∀ i, t i ≠ 0) →
    eval t (second.value - first.value) =
      sign * vol b c d e * (∏ i, t i ^ 3) *
        F (-(moved p ![b,c,d,e] t)) (-(moved p ![b,c,d,e] t))

theorem Comparison.zero {p b c d e w v : Vec} {sign : ℝ} {F : Fourth.Form Vec}
    (C : Comparison p b c d e w v sign F) (hs : sign ≠ 0) (hp : p = b+c+d)
    (hd : vol b c d e ≠ 0) (hw : w ∈ span ℝ {p,b,c}) (hv : v ∈ span ℝ {-p,b,c}) :
    F p p = 0 :=
  Placement.restrict hp hw hv C.left C.right C.first C.second F (mul_ne_zero hs hd) C.agree

end GravityAction.Intersection
