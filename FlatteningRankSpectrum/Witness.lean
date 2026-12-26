module

public import FlatteningRankSpectrum.Types

/-! Witnesses with a prescribed set of active axes, in arbitrary dimensions at least two. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open TensorFlatteningTests TensorFlatteningTests.Sufficiency Finset Module

variable {I F A : Type*} [Field F] [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [Fintype I] [DecidableEq I] {n : I → ℕ} {T : Tensor F n}

theorem bounded_product (hd : finrank F A = 2) (z : Index n)
    (l : A →ₗ[F] F) (f : (i : I) → Fin (n i) → A) :
    Bounded (fun x => l (∏ i, f i (x i)) : Tensor F n) := by
  intro c
  let B := finBasisOfFinrankEq F A hd
  let S := univ.filter (fun i => c i)
  let U (x : Index n) := ∏ i ∈ S, f i (x i)
  let V (y : Index n) := ∏ i ∈ Sᶜ, f i (y i)
  refine rank_of_two_products z (fun x => B.repr (U x) 0) (fun y => l (B 0 * V y))
    (fun x => B.repr (U x) 1) (fun y => l (B 1 * V y)) (fun x y => ?_)
  have h : ∏ i, f i (stitch c x y i) = U x * V y := by
    rw [← prod_mul_prod_compl S]
    congr 1
    · exact prod_congr rfl (fun i hi => by simp [stitch,(mem_filter.mp hi).2])
    exact prod_congr rfl (fun i hi => by
      have hc : c i = false := by simpa [S] using hi
      simp [stitch,hc])
  rw [h]
  conv_lhs => rw [← B.sum_repr (U x)]
  rw [Fin.sum_univ_two]
  simp [add_mul]

omit [FiniteDimensional F A] in
theorem generator [Nontrivial A] (hd : finrank F A = 2) :
    ∃ (θ : A) (l : A →ₗ[F] F), l 1 = 0 ∧ l θ = 1 := by
  have ex : ∃ θ : A, ∀ r : F, r • (1 : A) ≠ θ := by
    by_contra! h
    have he : finrank F A = 1 := (finrank_eq_one_iff_of_nonzero' _ one_ne_zero).mpr h
    omega
  obtain ⟨θ,hθ⟩ := ex
  have li : LinearIndependent F ![θ,1] := linearIndependent_fin2.mpr ⟨one_ne_zero,hθ⟩
  let B := Basis.mk li (li.span_eq_top_of_card_eq_finrank (by simp [hd])).ge
  have hb : B 1 = 1 := by simp [B]
  have hc : B 0 = θ := by simp [B]
  refine ⟨θ,B.coord 0,?_,?_⟩
  · rw [← hb]; simp
  rw [← hc]; simp

def Attains (F : Type*) [Field F] (n : I → ℕ) (S : Finset I) (r : ℕ) : Prop :=
  ∃ T : Tensor F n, Bounded T ∧ activeAxes T = S ∧ ordinary T = r

theorem sample (hn : ∀ i, 2 ≤ n i) (S : Finset I) (hs : 2 ≤ #S)
    [Nontrivial A] (hd : finrank F A = 2) :
    ∃ (T : Tensor F n) (l : A →ₗ[F] F) (f : (i : I) → Fin (n i) → A),
      Bounded T ∧ activeAxes T = S ∧ 2 ≤ ordinary T ∧ l ≠ 0 ∧ Nonempty (Chart T S l f) ∧
      ∀ i ∈ S, ∃ p : Fin 2 → Fin (n i), LinearIndependent F (fun j => f i (p j)) := by
  obtain ⟨θ,l,h1,hθ⟩ := generator hd
  let z : Index n := fun i => ⟨0,by have := hn i; omega⟩
  let w : Index n := fun i => ⟨1,hn i⟩
  let f (i : I) (v : Fin (n i)) := if i ∈ S ∧ v = w i then θ else 1
  let T : Tensor F n := fun x => l (∏ i, f i (x i))
  have hz (i) : f i (z i) = 1 := by simp [f,z,w]
  have h0 : T z = 0 := by simp [T,hz,h1]
  have he (i) (hi : i ∈ S) : T (Function.update z i (w i)) = 1 := by
    simp only [T,prod_update,hz,prod_const_one,mul_one]
    simp [f,hi,hθ]
  have ha (i : I) (hi : i ∈ S) : Active T i := by
    have hp : 0 < #(S.erase i) := by rw [card_erase_of_mem hi]; omega
    obtain ⟨j,hj⟩ := card_pos.mp hp
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    by_contra hn'
    unfold Active at hn'
    let x := Function.update z i (w i)
    let y := Function.update z j (w j)
    have eq := rank_one_swap (show (flat T (axis i)).rank ≤ 1 by omega) x y
    have e : stitch (axis i) y x = z := by
      funext k
      by_cases hk : k = i
      · subst k; simp [axis,stitch,y,ji.symm]
      simp [axis,stitch,hk,x]
    rw [e,h0,mul_zero,he i hi,he j hj,one_mul] at eq
    exact one_ne_zero eq
  have ha' : activeAxes T = S := by
    ext i
    rw [mem_active]
    refine ⟨fun hi => ?_,ha i⟩
    by_contra hi'
    have sep : Separated (axis i) T := by
      refine ⟨1,T,fun x y => ?_⟩
      rw [Pi.one_apply,one_mul]
      apply congrArg l
      refine prod_congr rfl (fun k _ => ?_)
      by_cases hk : k = i
      · subst k; simp [f,hi']
      simp [stitch,axis,hk]
    have := (rank_le_one_iff z).mpr sep
    unfold Active at hi
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by omega)
  refine ⟨T,l,f,bounded_product hd z l f,ha',active_lower (ha i hi),
    fun e => by simp [e] at hθ,⟨z,fun _ _ => 1,fun _ => rfl,fun x => ?_⟩,
    fun k hk => basis_columns (l := l) (f := f) (fun _ => rfl) (ha k hk)⟩
  have hm : ∏ k ∈ Sᶜ, f k (x k) = 1 :=
    prod_eq_one (fun k hk => by simp [f,mem_compl.mp hk])
  simp only [T,← prod_mul_prod_compl S (fun i => f i (x i)),hm,prod_const_one,one_mul,mul_one]

theorem attain_two (F : Type*) [Field F] (hn : ∀ i, 2 ≤ n i) {S : Finset I} (hs : 2 ≤ #S) :
    Attains F n S 2 := by
  obtain ⟨T,l,_,hT,ha,h2,_,⟨C⟩,_⟩ := sample hn S hs
    (QuadraticAlgebra.finrank_eq_two (0 : F) 1)
  refine ⟨T,hT,ha,le_antisymm (C.upper rfl ?_) h2⟩
  exact split_upper (z := 0) (w := 1) (by simp) (by simp) zero_ne_one l (by omega)

theorem attain_count (F : Type*) [Field F] (hn : ∀ i, 2 ≤ n i) {S : Finset I} (hs : 2 ≤ #S) :
    Attains F n S #S := by
  obtain ⟨T,_,_,hT,ha,h2,_,⟨C⟩,hf⟩ := sample hn S hs
    (QuadraticAlgebra.finrank_eq_two (0 : F) 0)
  exact ⟨T,hT,ha,chart_dual (z := 0) (by simp) (by simp) C (by omega) hf h2⟩

theorem attain_field {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]
    {l : K →ₗ[F] F} (hl : l ≠ 0) (hd : finrank F K = 2)
    (hn : ∀ i, 2 ≤ n i) {S : Finset I} (hs : 2 ≤ #S) : Attains F n S (R l #S) := by
  obtain ⟨T,_,_,hT,ha,_,hL,⟨C⟩,hf⟩ := sample hn S hs hd
  exact ⟨T,hT,ha,chart_field (AlgEquiv.refl : K ≃ₐ[F] K) hl hL C hd (by omega) hf⟩

end FlatteningRankSpectrum
