module

public import FlatteningRankSpectrum.Dual
public import QuadraticMultiplication.Doubling
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Classification on a fixed set of active axes. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open TensorFlatteningTests TensorFlatteningTests.Sufficiency Function Finset Module
open QuadraticAlgebra QuadraticMultiplication

variable {I F A K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {l : K →ₗ[F] F} {t r : ℕ}

/-- R is defined at positive arities. Its auxiliary value at zero is immaterial. -/
def R (l : K →ₗ[F] F) (s : ℕ) : ℕ :=
  match s with
  | 0 => 0
  | t+1 => QuadraticMultiplication.rank l (t+1)

theorem finite_equiv [Finite F] [Field A] [Algebra F A] [FiniteDimensional F A]
    (he : finrank F A = finrank F K) : Nonempty (A ≃ₐ[F] K) := by
  classical
  let := Fintype.ofFinite F
  let : Finite A := Module.finite_of_finite F
  let : Finite K := Module.finite_of_finite F
  let := Fintype.ofFinite A
  let := Fintype.ofFinite K
  have hc : Fintype.card A = Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := F),Module.card_eq_pow_finrank (K := F) (V := K),he]
  let := FiniteField.isSplittingField_sub A F
  have hh := FiniteField.isSplittingField_sub K F
  rw [← hc] at hh

  exact ⟨(Polynomial.IsSplittingField.algEquiv A (Polynomial.X ^ Fintype.card A - Polynomial.X)).trans
    (Polynomial.IsSplittingField.algEquiv K (Polynomial.X ^ Fintype.card A - Polynomial.X)).symm⟩

omit [FiniteDimensional F K] in
theorem transfer_formula [CommRing A] [Algebra F A] (e : A ≃ₐ[F] K)
    (L : A →ₗ[F] F) : Formula L t r ↔
    Decomposes (L.comp e.symm.toLinearMap) t r := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun j i => (f j i).comp e.symm.toLinearMap,fun x => ?_⟩
    simpa [map_prod] using hf (fun i => e.symm (x i))
  rintro ⟨f,hf⟩
  refine ⟨fun j i => (f j i).comp e.toLinearMap,fun x => ?_⟩
  simpa [map_prod] using hf (fun i => e (x i))

theorem field_length [CommRing A] [Algebra F A] (e : A ≃ₐ[F] K)
    (hl : l ≠ 0) {L : A →ₗ[F] F} (hL : L ≠ 0) (ht : 0 < t) :
    Formula L t r ↔ R l t ≤ r := by
  have hn : L.comp e.symm.toLinearMap ≠ 0 := by
    intro h
    apply hL
    ext x
    simpa using DFunLike.congr_fun h (e x)
  cases t with
  | zero => omega
  | succ t => rw [transfer_formula e,← rank_le_iff,R,rank_eq hn hl]

variable [Fintype I] [DecidableEq I] {n : I → ℕ} {T : Tensor F n}

theorem chart_field [CommRing A] [Algebra F A] (e : A ≃ₐ[F] K)
    (hl : l ≠ 0) {L : A →ₗ[F] F} (hL : L ≠ 0)
    {S : Finset I} {f : (i : I) → Fin (n i) → A} (C : Chart T S L f)
    (hd : finrank F A = 2) (ht : 0 < #S)
    (hb : ∀ i ∈ S, ∃ p : Fin 2 → Fin (n i), LinearIndependent F (fun j => f i (p j))) :
    ordinary T = R l #S :=
  le_antisymm (C.upper rfl ((field_length e hl hL ht).mpr le_rfl))
    ((field_length e hl hL ht).mp (C.lower rfl ht hd hb (cp_spec T)))

theorem chart_dual {a b z : F} (hz : z^2 = a + b*z) (hb : b = z+z)
    {L : QuadraticAlgebra F a b →ₗ[F] F}
    {S : Finset I} {f : (i : I) → Fin (n i) → QuadraticAlgebra F a b}
    (C : Chart T S L f) (ht : 0 < #S)
    (hf : ∀ i ∈ S, ∃ p : Fin 2 → Fin (n i), LinearIndependent F (fun j => f i (p j)))
    (h2 : 2 ≤ ordinary T) : ordinary T = #S := by
  have he : L (eps a b z) ≠ 0 := fun e => by
    have := C.upper rfl (dual_one hz e ht)
    omega
  refine le_antisymm ?_ (nil_lower _ (eps_sq hz hb) he
    (C.lower rfl ht (finrank_eq_two a b) hf (cp_spec T)))
  exact (C.upper (Nat.sub_add_cancel ht).symm (dual_upper hz hb L (#S-1))).trans
    (Nat.sub_add_cancel ht).le

theorem classification [Finite F] (h : Bounded T) {i : I} (hi : Active T i)
    (hl : l ≠ 0) (hd : finrank F K = 2) :
    ordinary T = 2 ∨ ordinary T = #(activeAxes T) ∨ ordinary T = R l #(activeAxes T) := by
  obtain ⟨a,b,L,f,hL,hf,⟨C⟩⟩ := chart_of_model (normal h hi) (active_nonzero hi)
  have ht : 0 < #(activeAxes T) := card_pos.mpr ⟨i,mem_active.mpr hi⟩
  have h2 := active_lower hi
  by_cases hr : ∃ z : F, z^2 = a + b*z
  · obtain ⟨z,hz⟩ := hr
    by_cases hb : b = z+z
    · exact Or.inr (Or.inl (chart_dual hz hb C ht hf h2))
    have hw : (b-z)^2 = a + b*(b-z) := by linear_combination hz
    have hn : z ≠ b-z := fun e => hb (by linear_combination -e)
    exact Or.inl (le_antisymm (C.upper rfl (split_upper hz hw hn L ht)) h2)
  push Not at hr
  let : Fact (∀ z : F, z^2 ≠ a + b*z) := ⟨hr⟩
  obtain ⟨e⟩ := finite_equiv ((finrank_eq_two a b).trans hd.symm)
  exact Or.inr (Or.inr (chart_field e hl hL C (finrank_eq_two a b) ht hf))

end FlatteningRankSpectrum
