module

public import FlatteningRankSpectrum.Witness

/-! Rank spectra, including spectra at fixed sets of active axes. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open TensorFlatteningTests TensorFlatteningTests.Sufficiency Finset Module QuadraticMultiplication
variable {I F K : Type*} [Fintype I] [DecidableEq I] [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] {l : K →ₗ[F] F}
    {n : I → ℕ} {S : Finset I} {r : ℕ}

def Occurs (F : Type*) [Field F] (n : I → ℕ) (r : ℕ) :=
  ∃ T : Tensor F n, Bounded T ∧ ordinary T = r

theorem empty_attains (F : Type*) [Field F] (hn : ∀ i, 2 ≤ n i) :
    Attains F n ∅ 0 ∧ Attains F n ∅ 1 := by
  have hz (c : I → Bool) : (flat (0 : Tensor F n) c).rank = 0 := Matrix.rank_zero
  have ho (c : I → Bool) : (flat (1 : Tensor F n) c).rank ≤ 1 :=
    (rank_le_one_iff (base hn)).mpr ⟨1,1,by simp⟩
  have ha (i : I) : ¬ Active (1 : Tensor F n) i := by
    unfold Active
    have := ho (axis i)
    omega
  refine ⟨⟨0,fun c => by simp [hz],?_,zero_rank⟩,
    ⟨1,fun c => (ho c).trans (by decide),?_,pure_rank ?_ ha⟩⟩
  · ext i; simp [Active,hz]
  · ext i; simp [ha]
  exact fun h => one_ne_zero (congrFun h (base hn) : (1 : F) = 0)

theorem lower_interval (F : Type*) [Field F] (hn : ∀ i, 2 ≤ n i) (hr : r ≤ Fintype.card I) :
    Occurs F n r := by
  have hm : ∃ S, Attains F n S r := by
    rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with h|h|h
    · subst r; exact ⟨_,(empty_attains F hn).1⟩
    · subst r; exact ⟨_,(empty_attains F hn).2⟩
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (show r ≤ #(univ : Finset I) by simpa)
    subst r
    exact ⟨S,attain_count F hn h⟩
  obtain ⟨_,T,hT,_,he⟩ := hm
  exact ⟨T,hT,he⟩

theorem R_lower (hl : l ≠ 0) (hd : finrank F K = 2) (s : ℕ) : s ≤ R l s := by
  cases s with
  | zero => omega
  | succ s => exact arity_le_rank hl hd.ge s

theorem R_strict (hl : l ≠ 0) (hd : finrank F K = 2) : StrictMono (R l) := by
  apply strictMono_nat_of_lt_succ
  intro s
  cases s with
  | zero => exact R_lower hl hd 1
  | succ s => exact rank_succ_ge hl hd.ge s

variable [Finite F]

theorem fixed_axes_iff (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i) :
    Attains F n S r ↔ (#S = 0 ∧ r ≤ 1) ∨
      (2 ≤ #S ∧ (r = 2 ∨ r = #S ∨ r = R l #S)) := by
  constructor
  · rintro ⟨T,hT,rfl,rfl⟩
    by_cases hi : ∃ i, Active T i
    · obtain ⟨i,hi⟩ := hi
      exact Or.inr ⟨many hi,classification hT hi hl hd⟩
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
  rcases hr with rfl|rfl|rfl
  · exact attain_two F hn hs
  · exact attain_count F hn hs
  exact attain_field hl hd hn hs

theorem small_R (hl : l ≠ 0) (hd : finrank F K = 2) {s : ℕ} (hs : s ≤ Nat.card F + 1) :
    R l s = s := by
  cases s with
  | zero => rfl
  | succ s => exact (rank_eq_arity_iff hl hd s).mpr (by omega)

/-- No restriction to binary dimensions or to tensors of full support. -/
theorem spectrum (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i)
    (hi : 1 ≤ Fintype.card I) :
    Occurs F n r ↔ r ≤ Fintype.card I ∨
      ∃ s, 3 ≤ s ∧ s ≤ Fintype.card I ∧ r = R l s := by
  constructor
  · rintro ⟨T,hT,he⟩
    have hf := (fixed_axes_iff hl hd hn (S := activeAxes T) (r := r)).mp ⟨T,hT,rfl,he⟩
    have hs := card_le_univ (activeAxes T)
    rcases hf with ⟨_,hr⟩|⟨h2,h|h|h⟩
    · omega
    · omega
    · omega
    by_cases h3 : 3 ≤ #(activeAxes T)
    · exact Or.inr ⟨_,h3,hs,h⟩
    have hq : 1 < Nat.card F := Finite.one_lt_card
    rw [small_R hl hd (by omega)] at h
    omega
  rintro (hr|⟨s,h3,hs,rfl⟩)
  · exact lower_interval F hn hr
  obtain ⟨S,_,hs'⟩ := exists_subset_card_eq (show s ≤ #(univ : Finset I) by simpa)
  subst s
  obtain ⟨T,hT,_,he⟩ := attain_field hl hd hn (show 2 ≤ #S by omega)
  exact ⟨T,hT,he⟩

theorem maximum (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i)
    (hi : 2 ≤ Fintype.card I) :
    IsGreatest {r | Occurs F n r} (R l (Fintype.card I)) := by
  constructor
  · obtain ⟨T,hT,_,he⟩ := attain_field hl hd hn (show 2 ≤ #(univ : Finset I) by simpa)
    exact ⟨T,hT,by simpa using he⟩
  intro r hr
  rcases (spectrum hl hd hn (by omega)).mp hr with h|⟨s,_,hs,rfl⟩
  · exact h.trans (R_lower hl hd _)
  exact (R_strict hl hd).monotone hs

theorem initial (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i)
    (hi : 1 ≤ Fintype.card I) (hq : Fintype.card I ≤ Nat.card F + 1) :
    Occurs F n r ↔ r ≤ Fintype.card I := by
  rw [spectrum hl hd hn hi,or_iff_left_iff_imp]
  rintro ⟨s,_,hs,rfl⟩
  rwa [small_R hl hd (hs.trans hq)]

theorem R_jump (hl : l ≠ 0) (hd : finrank F K = 2) :
    R l (Nat.card F + 2) = 2*(Nat.card F + 1) := rank_doubling hl hd

theorem gap (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i)
    (hq : Fintype.card I = Nat.card F + 2) :
    Occurs F n r ↔ r ≤ Nat.card F + 2 ∨ r = 2*(Nat.card F + 1) := by
  have h : 1 < Nat.card F := Finite.one_lt_card
  rw [spectrum hl hd hn (by omega),hq]
  by_cases hgt : r ≤ Nat.card F + 2
  · simp [hgt]
  simp only [hgt,false_or]
  constructor
  · rintro ⟨s,_,hs,rfl⟩
    by_cases he : s = Nat.card F + 2
    · rw [he,R_jump hl hd]
    exact (hgt ((small_R hl hd (by omega)).le.trans hs)).elim
  intro he
  exact ⟨_,by omega,le_rfl,he.trans (R_jump hl hd).symm⟩

theorem active_gap (hl : l ≠ 0) (hd : finrank F K = 2) (hn : ∀ i, 2 ≤ n i)
    (hq : Fintype.card I = Nat.card F + 2) :
    Attains F n univ r ↔ r = 2 ∨ r = Nat.card F + 2 ∨ r = 2*(Nat.card F + 1) := by
  rw [fixed_axes_iff hl hd hn,card_univ,hq,R_jump hl hd]
  omega

end FlatteningRankSpectrum
