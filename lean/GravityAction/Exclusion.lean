import GravityAction.Relabel
import Mathlib.Topology.Algebra.MvPolynomial

/-!
The fourth-order exclusion. Rotate one of the first four planes into
the second slot. Apply the same two placements to its generators and
their sum. The ten determining evaluations use this same quadratic.
Only the original polynomial is extended from generic data.
-/
noncomputable section
namespace GravityAction.Exclusion
open Rotations Frames PlaneCharts Intersection Quadratic Relabel Submodule

variable {P : Poly} {q : Data} {B : Fourth.Form Vec}

theorem shared_line (s : Relabel.Symbol P) (h : Represents P q B) (i : Coord)
    (r : Data) (hr : r = q ∘ turn i) {p v : Vec}
    (hpair : Oriented (r 0) (r 1) p v) (ht : localTest r p ≠ 0) :
    B p p = 0 := by
  obtain ⟨hp,hv⟩ : p ∈ span ℝ {r 0,r 1} ∧ v ∈ span ℝ {r 0,r 1} := by
    obtain ⟨x,y,_,he,hf⟩ := hpair
    exact ⟨mem_span_pair.mpr ⟨_,_,he⟩,mem_span_pair.mpr ⟨_,_,hf⟩⟩
  obtain ⟨b,c,d,u,y,z,he,hb,hc,hd,hn,h₀,h₁⟩ :=
    configuration (x := r 0) (y := r 1) (w := r 10) (e := r 8)
      (b₀ := r 2) (b₁ := r 3) (c₀ := r 4) (c₁ := r 5) (d₀ := r 6) (d₁ := r 7) hp hv ht
  let data : Data := ![p,v,b,u,c,y,d,z,r 8,r 9,r 10]
  have hz : Same (q ∘ turn i) data := by
    rw [← hr]
    refine ⟨rfl,fun j => ?_⟩
    cases j with
    | none => exact Oriented.self (r 8) (r 9)
    | some j =>
      fin_cases j
      · exact hpair
      · exact hb
      · exact hc
      · exact hd
  exact Relabel.compare s h hz hn he h₀ h₁

/-- All three samples can be required simultaneously when choosing
the generic frames. Their companions keep the same oriented area. -/
theorem restriction (s : Relabel.Symbol P) (h : Represents P q B)
    (i : Coord) (ht : score (q ∘ turn i) ≠ 0) :
    Polarization.OnPlane B (q (a i)) (q (b i)) := by
  let r := q ∘ turn i
  have hr {p v : Vec} (hv : Oriented (r 0) (r 1) p v) (hp : localTest r p ≠ 0) :
      B p p = 0 := shared_line s h i r rfl hv hp
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp ha
  have hu := hr (Oriented.self (r 0) (r 1)) h₀
  have hv := hr (p := r 1) (v := -(r 0))
    ⟨(0,1),(-1,0),by simp [Planes.det],by simp,by simp⟩ h₁
  have hw := hr (p := r 0 + r 1) (v := r 1)
    ⟨(1,1),(0,1),by simp [Planes.det],by simp,by simp⟩ hb
  intro x y
  change B (x • r 0 + y • r 1) (x • r 0 + y • r 1) = 0
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hu,hv] at hw ⊢
  linear_combination x*y*hw

theorem on_frame (s : Relabel.Symbol P) (hq : Good q) : value P q = 0 := by
  obtain ⟨B,hB⟩ := descent s.toLaws hq.full
  rw [hB.original]
  apply PlaneRank.determine (first q) hq.rank B
  have H (i) := restriction s hB i (hq.ready i)
  intro k
  fin_cases k
  · simpa [PlaneRank.samples,first,a,b] using H 0 1 0
  · simpa [PlaneRank.samples,first,a,b] using H 0 0 1
  · simpa [PlaneRank.samples,first,a,b] using H 1 1 0
  · simpa [PlaneRank.samples,first,a,b] using H 1 0 1
  · simpa [PlaneRank.samples,first,a,b] using H 0 1 1
  · simpa [PlaneRank.samples,first,a,b] using H 1 1 1
  · simpa [PlaneRank.samples,first,a,b] using H 2 1 0
  · simpa [PlaneRank.samples,first,a,b] using H 2 0 1
  · simpa [PlaneRank.samples,first,a,b] using H 3 1 0
  · simpa [PlaneRank.samples,first,a,b] using H 3 0 1

/-- No continuity of the choice of representatives, the quadratic or
the input coefficients is assumed. The polynomial in free variables
vanishes on a dense set, hence on all closed momenta. -/
theorem zero (s : Relabel.Symbol P) : P = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  let q : Data := Function.curry x
  change value P q = 0
  by_contra hn
  have hc : Continuous (value P) := P.continuous_eval.comp (show Continuous flatten from
    flatten.continuous_of_finiteDimensional)
  obtain ⟨r,hr,hg⟩ := nearby {z | value P z ≠ 0} (isOpen_ne_fun hc continuous_const) q hn
  exact hr (on_frame s hg)

end GravityAction.Exclusion
