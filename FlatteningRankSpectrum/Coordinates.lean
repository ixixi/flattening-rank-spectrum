module

public import FlatteningRankSpectrum.Normal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Ordinary rank and restriction to the active axes. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open TensorFlatteningTests TensorFlatteningTests.Sufficiency Function Finset Module

variable {I F A : Type*} [Field F] [Fintype I] {n : I → ℕ} {T : Tensor F n}

/-- Ordinary coordinate decompositions. Coefficients are written separately. -/
def CP (T : Tensor F n) (r : ℕ) : Prop :=
  ∃ (c : Fin r → F) (f : Fin r → (i : I) → Fin (n i) → F),
    ∀ x, T x = ∑ j, c j * ∏ i, f j i (x i)

theorem cp_exists (T : Tensor F n) : ∃ r, CP T r := by
  classical
  let e := (Fintype.equivFin (Index n)).symm
  refine ⟨_,fun j => T (e j),fun j i v => if v = e j i then 1 else 0,fun x => ?_⟩
  rw [← e.symm.sum_comp]
  simp [prod_boole,← funext_iff,mul_ite]

open scoped Classical in
def ordinary (T : Tensor F n) := Nat.find (cp_exists T)

theorem cp_spec (T : Tensor F n) : CP T (ordinary T) := by
  classical
  exact Nat.find_spec (cp_exists T)

theorem CP.upper {r : ℕ} (h : CP T r) : ordinary T ≤ r := by
  classical
  exact Nat.find_min' (cp_exists T) h

theorem zero_rank : ordinary (0 : Tensor F n) = 0 :=
  Nat.eq_zero_of_le_zero (CP.upper ⟨0,0,by simp⟩)

theorem positive (h : T ≠ 0) : 1 ≤ ordinary T := by
  have hc := cp_spec T
  by_contra! he
  rw [show ordinary T = 0 by omega] at hc
  obtain ⟨_,_,h0⟩ := hc
  exact h (funext fun x => by simpa using h0 x)

variable [DecidableEq I]

theorem prod_update {M : Type*} [CommMonoid M] (f : (i : I) → Fin (n i) → M)
    (x : Index n) (i : I) (v : Fin (n i)) :
    ∏ l, f l (update x i v l) = f i v * ∏ l ∈ univ.erase i, f l (x l) := by
  rw [← mul_prod_erase _ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl (fun l hl => by simp [(mem_erase.mp hl).1])

theorem active_lower {i : I} (h : Active T i) : 2 ≤ ordinary T := by
  have h1 := positive (active_nonzero h)
  by_contra! he
  have hc := cp_spec T
  rw [show ordinary T = 1 by omega] at hc
  obtain ⟨c,f,hf⟩ := hc
  obtain ⟨p,q,x,y,hn⟩ := columns i h
  apply hn
  simp [det,hf,prod_update]
  ring

theorem many {i : I} (h : Active T i) : 2 ≤ #(activeAxes T) := by
  by_contra! he
  have hm := mem_active.mpr h
  have eq : activeAxes T = {i} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by simp; omega) |>.symm
  have ha : ∀ j, Active T j → axis i j = true := by
    intro j hj
    have hj' := mem_active.mpr hj
    simp [axis,show j = i by simpa [eq] using hj']
  have hr := (rank_agree_active ha).le.trans (rank_constant T true)
  unfold Active at h
  omega

theorem peel (z : Index n) (hz : T z ≠ 0) (S : Finset I)
    (hs : ∀ i ∈ S, ¬ Active T i) (x : Index n) :
    T x = (∏ i ∈ S, T (update z i (x i)) / T z) *
      T (fun i => if i ∈ S then z i else x i) := by
  refine reset T (fun i v => T (update z i v) / T z) z x S (fun i hi t => ?_)
  have hn := hs i hi
  unfold Active at hn
  have he := rank_one_swap (show (flat T (axis i)).rank ≤ 1 by omega) t z
  have eq (u v : Index n) : stitch (axis i) u v = update v i (u i) := by
    funext l
    by_cases h : l = i
    · subst l; simp [stitch,axis]
    simp [stitch,axis,h]
  rw [eq,eq] at he
  rwa [div_mul_eq_mul_div,eq_div_iff hz]

theorem pure_rank (h : T ≠ 0) (hs : ∀ i, ¬ Active T i) : ordinary T = 1 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  refine le_antisymm (CP.upper ⟨fun _ => T z,fun _ i v => T (update z i v)/T z,fun x => ?_⟩)
    (positive h)
  simpa [mul_comm] using peel z hz univ (fun i _ => hs i) x

variable [CommRing A] [Algebra F A]

/-- The factor outside the selected axes is normalized at one tuple. -/
structure Chart (T : Tensor F n) (S : Finset I) (l : A →ₗ[F] F)
    (f : (i : I) → Fin (n i) → A) where
  z : Index n
  w : (i : I) → Fin (n i) → F
  one : ∀ i, w i (z i) = 1
  eval : ∀ x, T x = (∏ i ∈ Sᶜ, w i (x i)) * l (∏ i ∈ S, f i (x i))

/-- Each active coordinate table of a product presentation contains a basis. -/
theorem basis_columns {l : A →ₗ[F] F} {f : (i : I) → Fin (n i) → A}
    (h : ∀ x, T x = l (∏ i, f i (x i))) {i : I}
    (hi : Active T i) : ∃ p : Fin 2 → Fin (n i), LinearIndependent F (fun j => f i (p j)) := by
  obtain ⟨p,q,x,y,hn⟩ := columns i hi
  refine ⟨![p,q],linearIndependent_fin2.mpr ⟨?_,fun c hc => ?_⟩⟩
  · change f i q ≠ 0
    intro he
    exact hn (by simp [det,h,prod_update,he])
  change c • f i q = f i p at hc
  apply hn
  simp only [det,h,prod_update,← hc,smul_mul_assoc,map_smul,smul_eq_mul]
  ring

theorem chart_of_model (h : Model T) (ht : T ≠ 0) :
    ∃ a b : F, ∃ (l : QuadraticAlgebra F a b →ₗ[F] F) (f : (i : I) → Fin (n i) → QuadraticAlgebra F a b),
      l ≠ 0 ∧ (∀ i ∈ activeAxes T, ∃ p : Fin 2 → Fin (n i), LinearIndependent F (fun j => f i (p j))) ∧
      Nonempty (Chart T (activeAxes T) l f) := by
  obtain ⟨a,b,f,hf⟩ := h
  obtain ⟨z,hz⟩ := Function.ne_iff.mp ht
  change T z ≠ 0 at hz
  let S := activeAxes T
  let M := ∏ i ∈ Sᶜ, f i (z i)
  let l := (QuadraticAlgebra.imₗ (R := F) (a := a) (b := b)).comp (LinearMap.mul F _ M)
  have h1 (x : Index n) : T (fun i => if i ∈ Sᶜ then z i else x i) = l (∏ i ∈ S, f i (x i)) := by
    rw [hf,← prod_mul_prod_compl S,mul_comm]
    have h2 : (∏ i ∈ Sᶜ, f i (if i ∈ Sᶜ then z i else x i)) = M :=
      prod_congr rfl (fun i hi => by rw [ite_eq_left hi])
    have h3 : (∏ i ∈ S, f i (if i ∈ Sᶜ then z i else x i)) = ∏ i ∈ S, f i (x i) :=
      prod_congr rfl (fun i hi => by simp [hi])
    rw [h2,h3]
    rfl
  refine ⟨a,b,l,f,?_,?_,⟨z,fun i v => T (update z i v)/T z,
    fun i => by simp [hz],fun x => ?_⟩⟩
  · intro he
    exact hz (by simpa [he] using h1 z)
  · exact fun _ hi => basis_columns (l := QuadraticAlgebra.imₗ (R := F) (a := a) (b := b)) (f := f) hf (mem_active.mp hi)
  rw [← h1]
  exact peel z hz Sᶜ (fun i hi ha => (mem_compl.mp hi) (mem_active.mpr ha)) x

end FlatteningRankSpectrum
