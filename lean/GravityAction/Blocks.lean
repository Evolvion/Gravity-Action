import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finset.Card

/-! Vanishing on every pair of zero coordinate blocks forces high total degree.
The index type may also contain blocks that are never set to zero. -/
namespace GravityAction.Blocks
open MvPolynomial

variable {σ ι K : Type*} [Field K] [Infinite K]

/-- Passing to the coordinate subspace cannot change a coefficient supported on it. -/
theorem supportedCoefficient {p : MvPolynomial σ K} {d : σ →₀ ℕ}
    (hd : d ∈ p.support) (U : Set σ) (hu : ↑d.support ⊆ U)
    (hz : ∀ x : σ → K, (∀ i, i ∉ U → x i = 0) → eval x p = 0) :
    False := by
  classical
  let f : U → σ := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hk : killCompl hf p = 0 := by
    apply MvPolynomial.funext
    intro x
    let a : MvPolynomial σ K →ₐ[K] K := (aeval x).comp (killCompl hf)
    let y : σ → K := fun j => a (X j)
    have ha : a = aeval y := algHom_ext fun j => (aeval_X y j).symm
    have hy : ∀ i, i ∉ U → y i = 0 := by
      intro i hi
      have hnr : i ∉ Set.range f := by
        rintro ⟨j,rfl⟩
        exact hi j.property
      simp only [y, a, AlgHom.comp_apply, killCompl, aeval_X, dite_eq_right hnr, map_zero]
    rw [map_zero, ← aeval_eq_eval]
    change a p = 0
    rw [ha, aeval_eq_eval]
    exact hz y hy
  have hr : ↑d.support ⊆ Set.range f := fun i hi => ⟨⟨i,hu hi⟩,rfl⟩
  have hc := coeff_killCompl (p := p) (s := d.comapDomain f hf.injOn) hf
  rw [hk, Finsupp.mapDomain_comapDomain f hf d hr] at hc
  exact mem_support_iff.mp hd (by simpa using hc.symm)

/-- Each monomial in a polynomial of degree at most m−2 misses two of m
    disjoint coordinate blocks. Vanishing on every such subspace kills all terms. -/
theorem twoMissing (p : MvPolynomial σ K) (block : σ → ι) (J : Finset ι)
    (hd : p.totalDegree + 2 ≤ J.card)
    (hz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x : σ → K,
      (∀ a, block a = i ∨ block a = j → x a = 0) → eval x p = 0) :
    p = 0 := by
  classical
  apply support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d h
  have hc : d.support.card ≤ p.totalDegree := by
    calc
      _ = ∑ _a ∈ d.support, 1 := by simp
      _ ≤ ∑ a ∈ d.support, d a :=
        Finset.sum_le_sum (fun a ha => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha))
      _ ≤ _ := le_totalDegree h
  have hp : 1 < (J \ d.support.image block).card := by
    have h₁ := Finset.le_card_sdiff (d.support.image block) J
    have h₂ : (d.support.image block).card ≤ d.support.card := Finset.card_image_le
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hp
  obtain ⟨hi,hi'⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
  apply supportedCoefficient h {a | block a ≠ i ∧ block a ≠ j}
  · intro a ha
    exact ⟨fun he => hi' (Finset.mem_image.mpr ⟨a,ha,he⟩),
           fun he => hj' (Finset.mem_image.mpr ⟨a,ha,he⟩)⟩
  · intro x hx
    apply hz i hi j hj hij x
    intro a ha
    exact hx a fun h' => ha.elim h'.1 h'.2

end GravityAction.Blocks
