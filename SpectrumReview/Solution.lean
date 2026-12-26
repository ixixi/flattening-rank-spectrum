module

public import FlatteningRankSpectrum

/-! The comparison uses the least lengths of coordinate decompositions.
Below we identify both minima with those in the original proof library. -/

@[expose] public section
noncomputable section
namespace SpectrumReview
open Finset Module

variable {I H F : Type*} [Fintype I] [DecidableEq I] [Field F] {n : I → ℕ}

/-- A tensor assigns one field element to each full coordinate tuple. -/
abbrev Tensor (F : Type*) (n : I → ℕ) := ((i : I) → Fin (n i)) → F

/-- A partial tuple on one side of a Boolean cut. -/
abbrev Side (n : I → ℕ) (c : I → Bool) (b : Bool) :=
  (i : {i // c i = b}) → Fin (n i)

/-- Matrix flattening with row coordinates on the true side and column
coordinates on the false side, including the two constant cuts. -/
def flatten (T : Tensor F n) (c : I → Bool) : Matrix (Side n c true) (Side n c false) F :=
  Matrix.of fun x y => T fun i =>
    if h : c i = true then x ⟨i, h⟩ else y ⟨i, by simpa using h⟩

/-- Every flattening has matrix rank at most two over the base field. -/
def Bounded (T : Tensor F n) : Prop := ∀ c, (flatten T c).rank ≤ 2

/-- Axes for which the singleton flattening has rank at least two. -/
def active (T : Tensor F n) : Finset I := by
  classical
  exact univ.filter fun i => 2 ≤ (flatten T (fun j => decide (j = i))).rank

/-- Ordinary tensor rank over F, the minimum length of a sum of weighted
products of one-coordinate functions. An empty sum represents zero. -/
def ordinary (T : Tensor F n) : ℕ :=
  sInf {r : ℕ | ∃ (c : Fin r → F) (f : Fin r → (i : I) → Fin (n i) → F),
    ∀ x, T x = ∑ j, c j * ∏ i, f j i (x i)}

/-- A rank attained with all flattening ranks at most two. -/
def Occurs (F : Type*) [Field F] (n : I → ℕ) (r : ℕ) : Prop :=
  ∃ T : Tensor F n, Bounded T ∧ ordinary T = r

/-- A rank attained under the same bounds with exactly S active. -/
def Attains (F : Type*) [Field F] (n : I → ℕ) (S : Finset I) (r : ℕ) : Prop :=
  ∃ T : Tensor F n, Bounded T ∧ active T = S ∧ ordinary T = r

/-- For positive s, the least number of products of s linear forms needed
for the scalar multiplication form. The auxiliary value at zero is zero. -/
def productRank {K : Type*} [Field K] [Algebra F K] (l : K →ₗ[F] F) (s : ℕ) : ℕ :=
  match s with
  | 0 => 0
  | t+1 => sInf {r : ℕ | ∃ f : Fin r → Fin (t+1) → (K →ₗ[F] F), ∀ x : Fin (t+1) → K,
      l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)}

/-- Each column of X is a cut. A tensor passes if every listed cut has
flattening rank at most two. -/
def Pass (X : I → H → Bool) (T : Tensor F n) : Prop :=
  ∀ a, (flatten T (fun i => X i a)).rank ≤ 2

/-- Condition (W). A common cut separates both pairs of any four distinct axes. -/
def Four (X : I → H → Bool) : Prop :=
  ∀ ⦃i j k m : I⦄, i ≠ j → k ≠ m → k ≠ i → k ≠ j → m ≠ i → m ≠ j →
    ∃ a, X i a ≠ X j a ∧ X k a ≠ X m a

/-- Condition (T). Each axis of dimension at least three can be separated
from any two other axes by a single listed cut. -/
def Triple (n : I → ℕ) (X : I → H → Bool) : Prop :=
  ∀ ⦃i j k : I⦄, 3 ≤ n i → i ≠ j → i ≠ k → j ≠ k →
    ∃ a, X i a ≠ X j a ∧ X i a ≠ X k a

variable {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]
    {l : K →ₗ[F] F} {r : ℕ} {S : Finset I}

-- The library proves the existence of both decompositions first.
theorem active_eq (T : Tensor F n) :
    active T = TensorFlatteningTests.Sufficiency.activeAxes T := by
  ext i
  simp only [active, mem_filter, mem_univ, true_and,
    TensorFlatteningTests.Sufficiency.mem_active]
  rfl

omit [DecidableEq I] in
theorem ordinary_eq (T : Tensor F n) : ordinary T = FlatteningRankSpectrum.ordinary T := by
  exact Nat.sInf_def (s := {r | FlatteningRankSpectrum.CP T r})
    (FlatteningRankSpectrum.cp_exists T)

theorem productRank_eq (l : K →ₗ[F] F) (s : ℕ) :
    productRank l s = FlatteningRankSpectrum.R l s := by
  cases s with
  | zero => rfl
  | succ t =>
    exact Nat.sInf_def (s := {r | QuadraticMultiplication.Decomposes l (t+1) r})
      (QuadraticMultiplication.exists_length l (t+1))

theorem occurs_iff : Occurs F n r ↔ FlatteningRankSpectrum.Occurs F n r := by
  simp only [Occurs, ordinary_eq]
  rfl

theorem attains_iff : Attains F n S r ↔ FlatteningRankSpectrum.Attains F n S r := by
  simp only [Attains, active_eq, ordinary_eq]
  rfl

/-- Theorem 1.1. All finite-field ranks at a prescribed set of active axes,
the unrestricted spectrum and its maximum. Exactly one active axis is impossible. -/
theorem finite_spectrum [Finite F] (hl : l ≠ 0) (hd : finrank F K = 2)
    (hn : ∀ i, 2 ≤ n i) (hi : 2 ≤ Fintype.card I) :
    (∀ S : Finset I, ∀ r, Attains F n S r ↔
      (#S = 0 ∧ r ≤ 1) ∨ (2 ≤ #S ∧ (r = 2 ∨ r = #S ∨ r = productRank l #S))) ∧
    (∀ r, Occurs F n r ↔ r ≤ Fintype.card I ∨
      ∃ s, 3 ≤ s ∧ s ≤ Fintype.card I ∧ r = productRank l s) ∧
    IsGreatest {r | Occurs F n r} (productRank l (Fintype.card I)) := by
  simp only [attains_iff, occurs_iff, productRank_eq]
  exact ⟨fun _ _ => FlatteningRankSpectrum.fixed_axes_iff hl hd hn,
    fun _ => FlatteningRankSpectrum.spectrum hl hd hn (by omega),
    FlatteningRankSpectrum.maximum hl hd hn hi⟩

/-- Theorem 1.1. A rank above the number of axes determines the number
of active axes uniquely. -/
theorem active_count [Finite F] (hn : ∀ i, 2 ≤ n i) (hi : 2 ≤ Fintype.card I)
    (hr : Fintype.card I < r) {S U : Finset I} (hS : Attains F n S r)
    (hU : Attains F n U r) : #S = #U := by
  obtain ⟨a, ha⟩ := FlatteningRankSpectrum.missing_value F
  let _ : Fact (∀ z : F, z^2 ≠ a + 1*z) := ⟨ha⟩
  have hl : QuadraticAlgebra.imₗ a 1 ≠ 0 := by
    intro h
    exact one_ne_zero (DFunLike.congr_fun h ⟨0,1⟩ : (1 : F) = 0)
  have hd := QuadraticAlgebra.finrank_eq_two a 1
  have hf := (finite_spectrum hl hd hn hi).1
  have he (V : Finset I) (hv : Attains F n V r) :
      r = FlatteningRankSpectrum.R (QuadraticAlgebra.imₗ a 1) #V := by
    rw [← productRank_eq]
    have := card_le_univ V
    have := (hf V r).mp hv
    omega
  exact (FlatteningRankSpectrum.R_strict hl hd).injective ((he S hS).symm.trans (he U hU))

/-- Theorem 1.2. The spectrum is an interval precisely through q + 1 axes,
and its last point in that range is the number of axes. -/
theorem interval [Finite F] (hl : l ≠ 0) (hd : finrank F K = 2)
    (hn : ∀ i, 2 ≤ n i) (hi : 2 ≤ Fintype.card I) :
    ((∀ r, r ≤ productRank l (Fintype.card I) → Occurs F n r) ↔
      Fintype.card I ≤ Nat.card F + 1) ∧
    (Fintype.card I ≤ Nat.card F + 1 → ∀ r, Occurs F n r ↔ r ≤ Fintype.card I) := by
  simp only [occurs_iff, productRank_eq]
  exact ⟨FlatteningRankSpectrum.interval_iff hl hd hn,
    fun hq _ => FlatteningRankSpectrum.initial hl hd hn (by omega) hq⟩

/-- Theorem 1.2. At q + 2 axes the two spectra have explicit descriptions
without choosing a quadratic extension or a linear functional. -/
theorem boundary (F : Type*) [Field F] [Finite F] (hn : ∀ i, 2 ≤ n i)
    (hq : Fintype.card I = Nat.card F + 2) :
    (Occurs F n r ↔ r ≤ Nat.card F + 2 ∨ r = 2 * (Nat.card F + 1)) ∧
    (Attains F n univ r ↔ r = 2 ∨ r = Nat.card F + 2 ∨ r = 2 * (Nat.card F + 1)) := by
  simp only [occurs_iff, attains_iff]
  exact FlatteningRankSpectrum.boundary F hn hq

/-- Theorem 1.2. Beyond the first gap the runner-up is itself attained,
lies above the number of axes, and is at least three below the maximum. -/
theorem runner_up [Finite F] (hl : l ≠ 0) (hd : finrank F K = 2)
    (hn : ∀ i, 2 ≤ n i) (hi : Nat.card F + 3 ≤ Fintype.card I) :
    IsGreatest {r | Occurs F n r ∧ r < productRank l (Fintype.card I)}
      (productRank l (Fintype.card I - 1)) ∧
    productRank l (Fintype.card I - 1) + 3 ≤ productRank l (Fintype.card I) ∧
    Fintype.card I < productRank l (Fintype.card I - 1) := by
  simp only [occurs_iff, productRank_eq]
  exact FlatteningRankSpectrum.runner_up hl hd hn hi

/-- Theorem 1.3. A gap means that a missing rank has a larger attained
rank. The criterion applies to every field and every positive arity. -/
theorem gap_iff (F : Type*) [Field F] (hn : ∀ i, 2 ≤ n i) (hi : 1 ≤ Fintype.card I) :
    (∃ r m : ℕ, r < m ∧ ¬ Occurs F n r ∧ Occurs F n m) ↔
      Finite F ∧ Nat.card F + 2 ≤ Fintype.card I := by
  simp only [occurs_iff]
  exact FlatteningRankSpectrum.hasGap_iff F hn hi

/-- Theorem 1.3. The unrestricted and prescribed spectra over infinite fields. -/
theorem infinite_spectrum (F : Type*) [Field F] [Infinite F] (hn : ∀ i, 2 ≤ n i)
    (hi : 1 ≤ Fintype.card I) :
    (∀ r, Occurs F n r ↔ r ≤ Fintype.card I) ∧
    (∀ S : Finset I, ∀ r, Attains F n S r ↔
      (#S = 0 ∧ r ≤ 1) ∨ (2 ≤ #S ∧ (r = 2 ∨ r = #S))) := by
  simp only [occurs_iff, attains_iff]
  exact ⟨fun _ => FlatteningRankSpectrum.spectrum_infinite F hn hi,
    fun _ _ => FlatteningRankSpectrum.fixed_axes_infinite F hn⟩

/-- Theorem 2.1. Over any field, the bounded tensors are exactly coefficients
of ω in products in the quadratic algebra with ω² = a + bω. -/
theorem product_model [Nonempty I] (hn : ∀ i, 2 ≤ n i) (T : Tensor F n) :
    Bounded T ↔ ∃ a b : F, ∃ f : (i : I) → Fin (n i) → QuadraticAlgebra F a b,
      ∀ x, T x = (∏ i, f i (x i)).im := by
  exact FlatteningRankSpectrum.model_iff hn

/-- Corollary 6.1. The two separation conditions characterize exact detection.
The four-axis condition alone preserves every spectrum with at least four active axes. -/
theorem cut_criteria (F : Type*) [Field F] (hn : ∀ i, 2 ≤ n i)
    (hi : 4 ≤ Fintype.card I) (X : I → H → Bool) :
    ((∀ T : Tensor F n, Pass X T ↔ Bounded T) ↔ Four X ∧ Triple n X) ∧
    (Four X → ∀ S : Finset I, 4 ≤ #S → ∀ r,
      (∃ T : Tensor F n, Pass X T ∧ active T = S ∧ ordinary T = r) ↔ Attains F n S r) := by
  simp only [active_eq, ordinary_eq, attains_iff]
  exact ⟨FlatteningRankSpectrum.tests F hn hi,
    fun hw _ hs _ => FlatteningRankSpectrum.passing_active F hn hw hs⟩

/-- Corollary 6.2. The same list of nonconstant cuts works across all fields
and dimensions, with repetitions allowed. It preserves every prescribed spectrum,
the unrestricted spectrum and the field criterion for a gap. -/
theorem uniform_tests (hi : 4 ≤ Fintype.card I) :
    ∃ X : I → Fin (5 * Nat.clog 2 (Fintype.card I) - 2) → Bool,
      (∀ a, ∃ i j, X i a ≠ X j a) ∧
      ∀ (F : Type*) [Field F] (n : I → ℕ), (∀ i, 2 ≤ n i) →
        (∀ T : Tensor F n, Pass X T ↔ Bounded T) ∧
        (∀ S r, (∃ T : Tensor F n, Pass X T ∧ active T = S ∧ ordinary T = r) ↔
          Attains F n S r) ∧
        (∀ r, (∃ T : Tensor F n, Pass X T ∧ ordinary T = r) ↔ Occurs F n r) ∧
        ((∃ r m : ℕ, r < m ∧ ¬ (∃ T : Tensor F n, Pass X T ∧ ordinary T = r) ∧
          (∃ T : Tensor F n, Pass X T ∧ ordinary T = m)) ↔
          Finite F ∧ Nat.card F + 2 ≤ Fintype.card I) := by
  simp only [active_eq, ordinary_eq, attains_iff, occurs_iff]
  exact FlatteningRankSpectrum.uniform_tests hi

end SpectrumReview
