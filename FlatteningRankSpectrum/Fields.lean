module

public import FlatteningRankSpectrum.Consequences
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The interval over every infinite field and the gap criterion over arbitrary fields. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open TensorFlatteningTests TensorFlatteningTests.Sufficiency Function Finset Module
open QuadraticAlgebra QuadraticMultiplication
variable {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    {n : I → ℕ} {S : Finset I} {r : ℕ} {T : Tensor F n}

/-- In the irreducible case the algebra is itself a quadratic extension.
An infinite ground field supplies enough nodes for every finite arity. -/
theorem classification_infinite [Infinite F] (h : Bounded T) {i : I} (hi : Active T i) :
    ordinary T = 2 ∨ ordinary T = #(activeAxes T) := by
  obtain ⟨a,b,L,f,hL,hf,⟨C⟩⟩ := chart_of_model (normal h hi) (active_nonzero hi)
  have ht : 0 < #(activeAxes T) := card_pos.mpr ⟨i,mem_active.mpr hi⟩
  have h2 := active_lower hi
  by_cases hr : ∃ z : F, z^2 = a + b*z
  · obtain ⟨z,hz⟩ := hr
    by_cases hb : b = z+z
    · exact Or.inr (chart_dual hz hb C ht hf h2)
    have hw : (b-z)^2 = a + b*(b-z) := by linear_combination hz
    have hn : z ≠ b-z := fun e => hb (by linear_combination -e)
    exact Or.inl (le_antisymm (C.upper rfl (split_upper hz hw hn L ht)) h2)
  push Not at hr
  let : Fact (∀ z : F, z^2 ≠ a + b*z) := ⟨hr⟩
  have he := chart_field AlgEquiv.refl
    hL hL C (finrank_eq_two a b) ht hf
  right
  generalize #(activeAxes T) = s at he ht ⊢
  cases s with
  | zero => omega
  | succ s => exact he.trans (rank_of_infinite hL (finrank_eq_two a b) s)

theorem fixed_axes_infinite (F : Type*) [Field F] [Infinite F] (hn : ∀ i, 2 ≤ n i) :
    Attains F n S r ↔ (#S = 0 ∧ r ≤ 1) ∨
      (2 ≤ #S ∧ (r = 2 ∨ r = #S)) := by
  constructor
  · rintro ⟨T,hT,rfl,rfl⟩
    by_cases hi : ∃ i, Active T i
    · obtain ⟨i,hi⟩ := hi
      exact Or.inr ⟨many hi,classification_infinite hT hi⟩
    push Not at hi
    refine Or.inl ⟨card_eq_zero.mpr (by ext; simp [hi]),?_⟩
    by_cases h : T = 0
    · simp [h,zero_rank]
    exact (pure_rank h hi).le
  rintro (⟨hs,hr⟩|⟨hs,hr⟩)
  · rw [card_eq_zero.mp hs]
    rcases (show r = 0 ∨ r = 1 by omega) with h|h
    · subst r; exact (empty_attains F hn).1
    subst r; exact (empty_attains F hn).2
  rcases hr with rfl|rfl
  · exact attain_two F hn hs
  exact attain_count F hn hs

theorem spectrum_infinite (F : Type*) [Field F] [Infinite F] (hn : ∀ i, 2 ≤ n i)
    (hi : 1 ≤ Fintype.card I) : Occurs F n r ↔ r ≤ Fintype.card I := by
  refine ⟨?_,lower_interval F hn⟩
  rintro ⟨T,hT,hr⟩
  have hf := (fixed_axes_infinite F hn (S := activeAxes T) (r := r)).mp ⟨T,hT,rfl,hr⟩
  have hs := card_le_univ (activeAxes T)
  omega

open Polynomial in
/-- Monic quadratics in the normal form split over an algebraically closed field. -/
theorem root_of_algClosed [IsAlgClosed F] (a b : F) : ∃ z : F, z^2 = a + b*z := by
    let p := C (1 : F) * X ^ 2 + C (-b) * X + C (-a)
    have hp : p.degree ≠ 0 := by rw [degree_quadratic one_ne_zero]; decide
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p hp
    simp [Polynomial.IsRoot,p] at hz
    exact ⟨z,by linear_combination hz⟩

theorem infinite_of_quadratic_roots (h : ∀ a b : F, ∃ z : F, z^2 = a + b*z) :
    Infinite F := by
  rcases finite_or_infinite F with hf | hf
  · obtain ⟨a,ha⟩ := missing_value F
    obtain ⟨z,hz⟩ := h a 1
    exact (ha z hz).elim
  exact hf

theorem spectrum_algClosed (F : Type*) [Field F] [IsAlgClosed F] (hn : ∀ i, 2 ≤ n i)
    (hi : 1 ≤ Fintype.card I) : Occurs F n r ↔ r ≤ Fintype.card I :=
  spectrum_infinite F hn hi

/-- A missing nonnegative integer with a larger attained rank. -/
def HasGap (F : Type*) [Field F] (n : I → ℕ) :=
  ∃ r m : ℕ, r < m ∧ ¬ Occurs F n r ∧ Occurs F n m

/-- The exact field and arity criterion, without a choice of extension or functional. -/
theorem hasGap_iff (F : Type*) [Field F] (hn : ∀ i, 2 ≤ n i)
    (hi : 1 ≤ Fintype.card I) :
    HasGap F n ↔ Finite F ∧ Nat.card F + 2 ≤ Fintype.card I := by
  rcases finite_or_infinite F with hf | hf
  · obtain ⟨a,ha⟩ := missing_value F
    let _ : Fact (∀ z : F, z^2 ≠ a + 1*z) := ⟨ha⟩
    have hl : imₗ a 1 ≠ 0 := by
      intro h
      exact one_ne_zero (DFunLike.congr_fun h ⟨0,1⟩ : (1 : F) = 0)
    have hd := finrank_eq_two a 1
    constructor
    · rintro ⟨r,m,hr,hg,hm⟩
      refine ⟨hf,?_⟩
      by_contra! he
      have h := (initial hl hd hn hi (by omega) (r := m)).mp hm
      exact hg (lower_interval F hn (hr.le.trans h))
    rintro ⟨_,hq⟩
    have hg := mt (interval_iff hl hd hn).mp (by omega)
    push Not at hg
    obtain ⟨r,hr,hg⟩ := hg
    have hm := (maximum hl hd hn (by omega)).1
    exact ⟨r,_,lt_of_le_of_ne hr (fun e => hg (e.symm ▸ hm)),hg,hm⟩
  constructor
  · rintro ⟨r,m,hr,hg,hm⟩
    exact (hg ((spectrum_infinite F hn hi).mpr
      (hr.le.trans ((spectrum_infinite F hn hi).mp hm)))).elim
  rintro ⟨h,_⟩
  exact hf.false.elim

end FlatteningRankSpectrum
