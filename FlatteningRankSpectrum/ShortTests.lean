module

public import FlatteningRankSpectrum.Fields
public import TensorFlatteningTests.Logarithmic
public import TensorFlatteningTests.Quartets

/-! Counting all cuts and transferring the spectra to one uniform test list. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open TensorFlatteningTests TensorFlatteningTests.Sufficiency Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Count Boolean columns and nonconstant cuts up to reversal separately. -/
theorem all_cuts (i : I) :
    Fintype.card (I → Bool) = 2 ^ Fintype.card I ∧
    #((univ.image (away i)).erase ∅) = 2 ^ (Fintype.card I - 1) - 1 := by
  exact ⟨by simp,cut_count i⟩

/-- One list, chosen before the field and dimensions, keeps each spectrum
with prescribed active axes and the field criterion for a gap overall. -/
theorem uniform_tests (hi : 4 ≤ Fintype.card I) :
    ∃ X : I → Fin (5 * Nat.clog 2 (Fintype.card I) - 2) → Bool,
      (∀ a, ∃ i j, X i a ≠ X j a) ∧
      ∀ (F : Type*) [Field F] (n : I → ℕ), (∀ i, 2 ≤ n i) →
        (∀ T : Tensor F n, Pass X T ↔ Bounded T) ∧
        (∀ S r, (∃ T : Tensor F n, Pass X T ∧ activeAxes T = S ∧ ordinary T = r) ↔
          Attains F n S r) ∧
        (∀ r, (∃ T : Tensor F n, Pass X T ∧ ordinary T = r) ↔ Occurs F n r) ∧
        ((∃ r m : ℕ, r < m ∧ ¬ (∃ T : Tensor F n, Pass X T ∧ ordinary T = r) ∧
          (∃ T : Tensor F n, Pass X T ∧ ordinary T = m)) ↔
          Finite F ∧ Nat.card F + 2 ≤ Fintype.card I) := by
  obtain ⟨X,_,hx,hu⟩ := uniform_logarithmic hi
  refine ⟨X,hx,?_⟩
  intro F _ n hn
  have ht := (tests F hn hi (X := X)).mpr ((detects_iff_four_triple hn hi).mp (hu F n hn))
  refine ⟨ht,?_⟩
  simp only [ht]
  exact ⟨fun _ _ => Iff.rfl,fun _ => Iff.rfl,hasGap_iff F hn (by omega)⟩

end FlatteningRankSpectrum
