module

public import FlatteningRankSpectrum.Spectrum
public import TensorFlatteningTests.Complete

/-! Gaps after the first jump and transfer to prescribed cuts. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open TensorFlatteningTests TensorFlatteningTests.Sufficiency Finset Module QuadraticMultiplication
variable {I H F K : Type*} [Fintype I] [DecidableEq I] [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] [Finite F] {l : K →ₗ[F] F}
    {n : I → ℕ} {S : Finset I} {r s : ℕ} {T : Tensor F n}

/-- Above the arity, the rank specifies the number of active axes. -/
theorem determines_count (hl : l ≠ 0) (hd : finrank F K = 2) (hT : Bounded T)
    (hr : Fintype.card I < ordinary T) (he : ordinary T = R l s)
    (hn : ∀ i, 2 ≤ n i) (hi : 1 ≤ Fintype.card I) : #(activeAxes T) = s := by
  have ho := (fixed_axes_iff hl hd hn (S := activeAxes T) (r := ordinary T)).mp
    ⟨T,hT,rfl,rfl⟩
  have hc := card_le_univ (activeAxes T)
  apply (R_strict hl hd).injective
  omega

omit [Finite F] in
theorem R_eq [NeZero s] : R l s = rank l s := by
  cases s with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ s => rfl

theorem R_spacing (hl : l ≠ 0) (hd : finrank F K = 2) (hs : Nat.card F + 2 ≤ s) :
    R l s + 3 ≤ R l (s+1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h := (R_jump hl hd).symm.le.trans ((R_strict hl hd).monotone hs)
  have hc : 2 < R l s ⌈/⌉ Nat.card F := by
    by_contra! he
    have := (ceilDiv_le_iff_le_mul (show 0 < Nat.card F by omega)).mp he
    omega
  cases s with
  | zero => omega
  | succ s =>
    exact (Nat.add_le_add_left hc _).trans (rank_ceil_lower hl hd s)

/-- One or more axes after the jump, the runner-up is realized by deleting
exactly one active axis. -/
theorem runner_up (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i)
    (hi : Nat.card F + 3 ≤ Fintype.card I) :
    IsGreatest {r | Occurs F n r ∧ r < R l (Fintype.card I)} (R l (Fintype.card I - 1)) ∧
    R l (Fintype.card I - 1) + 3 ≤ R l (Fintype.card I) ∧
    Fintype.card I < R l (Fintype.card I - 1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hs : Nat.card F + 2 ≤ Fintype.card I - 1 := by omega
  have h1 := R_spacing hl hd hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card I)] at h1
  have h2 : Fintype.card I < R l (Fintype.card I - 1) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hs
    rw [hj]
    have he : 2*(Nat.card F + 1) + 3*j ≤ R l (Nat.card F + 2 + j) :=
      by rw [R_eq]; exact rank_linear_after_doubling hl hd j
    omega
  refine ⟨⟨⟨(spectrum hl hd hn (by omega)).mpr (Or.inr ⟨_,by omega,by omega,rfl⟩),
    by omega⟩,?_⟩,h1,h2⟩
  rintro r ⟨hr,lt⟩
  rcases (spectrum hl hd hn (by omega)).mp hr with h|⟨s,_,hs,rfl⟩
  · omega
  apply (R_strict hl hd).monotone
  by_contra! he
  have hh : s = Fintype.card I := by omega
  exact lt.ne (by rw [hh])

theorem interval_iff (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i) :
    (∀ r, r ≤ R l (Fintype.card I) → Occurs F n r) ↔ Fintype.card I ≤ Nat.card F + 1 := by
  refine ⟨fun h => ?_,fun hs r hr => lower_interval F hn (hr.trans (small_R hl hd hs).le)⟩
  have hq : 1 < Nat.card F := Finite.one_lt_card
  by_contra! hs
  by_cases he : Fintype.card I = Nat.card F + 2
  · have hr := h (Nat.card F + 3) (by rw [he,R_jump hl hd]; omega)
    rw [gap hl hd hn he] at hr
    omega
  obtain ⟨hg,hg',_⟩ := runner_up hl hd hn (by omega)
  have hr := h (R l (Fintype.card I - 1) + 1) (by omega)
  have : R l (Fintype.card I - 1) + 1 ≤ R l (Fintype.card I - 1) := hg.2 ⟨hr,by omega⟩
  omega

/-- A characterization of the lists for which exactly the bounded tensors pass. -/
theorem tests (F : Type*) [Field F] {X : I → H → Bool} (hn : ∀ i, 2 ≤ n i)
    (hi : 4 ≤ Fintype.card I) :
    (∀ T : Tensor F n, Pass X T ↔ Bounded T) ↔ Four X ∧ Triple n X := by
  rw [← detects_iff_four_triple (K := F) hn hi,detects_iff]
  exact ⟨fun h T => (h T).mp,fun h T => ⟨h T,fun ha _ => ha _⟩⟩

theorem passing_spectrum (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i)
    (hi : 4 ≤ Fintype.card I) {X : I → H → Bool} (hw : Four X) (ht : Triple n X) :
    (∃ T : Tensor F n, Pass X T ∧ ordinary T = r) ↔ r ≤ Fintype.card I ∨
      ∃ s, 3 ≤ s ∧ s ≤ Fintype.card I ∧ r = R l s := by
  simp only [(tests F hn hi).mpr ⟨hw,ht⟩]
  exact spectrum hl hd hn (by omega)

/-- There is no need for the triple condition if four active axes are guaranteed. -/
theorem passing_active (F : Type*) [Field F] (hn : ∀ i, 2 ≤ n i)
    {X : I → H → Bool} (hw : Four X) (hs : 4 ≤ #S) :
    (∃ T : Tensor F n, Pass X T ∧ activeAxes T = S ∧ ordinary T = r) ↔ Attains F n S r := by
  constructor
  · rintro ⟨T,hp,ha,hr⟩
    exact ⟨T,four_active (base hn) hw hp (ha.symm ▸ hs),ha,hr⟩
  rintro ⟨T,hT,ha,hr⟩
  exact ⟨T,fun _ => hT _,ha,hr⟩

/-- A quadratic extension always exists, including in characteristic two. -/
theorem missing_value (F : Type*) [Field F] [Finite F] :
    ∃ a : F, ∀ z : F, z^2 ≠ a + 1*z := by
  by_contra! h
  have hs : Function.Surjective (fun z : F => z^2-z) := by
    intro a
    obtain ⟨z,hz⟩ := h a
    exact ⟨z,by change z^2-z = a; rw [hz]; ring⟩
  exact zero_ne_one ((Finite.injective_iff_surjective.mpr hs) (show (0:F)^2-0 = 1^2-1 by simp))

/-- The boundary spectrum needs no extension or functional as input. -/
theorem boundary (F : Type*) [Field F] [Finite F] (hn : ∀ i, 2 ≤ n i)
    (hq : Fintype.card I = Nat.card F + 2) :
    (Occurs F n r ↔ r ≤ Nat.card F + 2 ∨ r = 2*(Nat.card F + 1)) ∧
    (Attains F n univ r ↔ r = 2 ∨ r = Nat.card F + 2 ∨ r = 2*(Nat.card F + 1)) := by
  obtain ⟨a,ha⟩ := missing_value F
  let _ : Fact (∀ z : F, z^2 ≠ a + 1*z) := ⟨ha⟩
  have hl : QuadraticAlgebra.imₗ a 1 ≠ 0 := by
    intro h
    exact one_ne_zero (DFunLike.congr_fun h ⟨0,1⟩ : (1 : F) = 0)
  have hd := QuadraticAlgebra.finrank_eq_two a 1
  exact ⟨gap hl hd hn hq,active_gap hl hd hn hq⟩

theorem R_canonical {E : Type*} [Field E] [Algebra F E] [FiniteDimensional F E]
    {L : E →ₗ[F] F} (hL : L ≠ 0) (hE : finrank F E = 2)
    (hl : l ≠ 0) (hd : finrank F K = 2) (s : ℕ) : R L s = R l s := by
  obtain ⟨e⟩ := finite_equiv (hE.trans hd.symm)
  cases s with
  | zero => rfl
  | succ s =>
    have h := field_length (r := R L (s+1)) e hl hL (Nat.succ_pos s)
    have g := field_length (r := R l (s+1)) e.symm hL hl (Nat.succ_pos s)
    exact le_antisymm (g.mp (rank_spec l _)) (h.mp (rank_spec L _))

omit [Finite F] in
theorem cp_unweighted [Nonempty I] :
    CP T r ↔ ∃ f : Fin r → (i : I) → Fin (n i) → F, ∀ x, T x = ∑ j, ∏ i, f j i (x i) := by
  constructor
  · rintro ⟨c,f,h⟩
    obtain ⟨k⟩ := ‹Nonempty I›
    refine ⟨fun j i v => (if k = i then c j else 1) * f j i v,fun x => ?_⟩
    rw [h]
    simp only [prod_mul_distrib,Fintype.prod_ite_eq]
  rintro ⟨f,h⟩
  exact ⟨1,f,fun x => by simpa using h x⟩

omit [Finite F] in
/-- A set-theoretic parametrization over any field. -/
theorem model_iff [Nonempty I] (hn : ∀ i, 2 ≤ n i) :
    Bounded T ↔ Model T := by
  constructor
  · intro ht
    by_cases ha : ∃ i, Active T i
    · obtain ⟨i,hi⟩ := ha
      exact normal ht hi
    push Not at ha
    by_cases h0 : T = 0
    · exact ⟨0,0,fun _ _ => 1,fun x => by simp [h0,QuadraticAlgebra.im_one]⟩
    have hc := cp_spec T
    rw [pure_rank h0 ha,cp_unweighted] at hc
    obtain ⟨f,hf⟩ := hc
    obtain ⟨k⟩ := ‹Nonempty I›
    let e : QuadraticAlgebra F 0 0 := ⟨0,1⟩
    refine ⟨0,0,fun i v => f 0 i v • (if k = i then e else 1),fun x => ?_⟩
    rw [prod_smul]
    simpa [e] using hf x
  rintro ⟨a,b,f,hf⟩
  rw [show T = _ from funext hf]
  exact bounded_product (QuadraticAlgebra.finrank_eq_two a b) (base hn)
    (QuadraticAlgebra.imₗ a b) f

theorem binary (F : Type*) [Field F] [Finite F] (hf : Nat.card F = 2)
    (hn : ∀ i, 2 ≤ n i) (hi : Fintype.card I = 4) :
    (Occurs F n r ↔ r ≤ 4 ∨ r = 6) ∧
    (Attains F n univ r ↔ r = 2 ∨ r = 4 ∨ r = 6) := by
  simpa [hf] using boundary F (r := r) hn (by omega)

/-- At the first gap four-axis separation alone determines the spectrum with all axes active. -/
theorem passing_boundary (F : Type*) [Field F] [Finite F] (hn : ∀ i, 2 ≤ n i)
    (hq : Fintype.card I = Nat.card F + 2) {X : I → H → Bool} (hw : Four X) :
    (∃ T : Tensor F n, Pass X T ∧ activeAxes T = univ ∧ ordinary T = r) ↔
      r = 2 ∨ r = Nat.card F + 2 ∨ r = 2*(Nat.card F + 1) := by
  have hf : 1 < Nat.card F := Finite.one_lt_card
  rw [passing_active F hn hw (by rw [card_univ]; omega)]
  exact (boundary F hn hq).2

end FlatteningRankSpectrum
