module

public import FlatteningRankSpectrum.Coordinates
public import QuadraticMultiplication.Rank

/-! The transport is two-sided, with no assumption on the lengths of shortest formulas. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open TensorFlatteningTests TensorFlatteningTests.Sufficiency Function Finset Module

variable {I F A : Type*} [Field F] [CommRing A] [Algebra F A] {r t : ℕ}

def Formula (l : A →ₗ[F] F) (t r : ℕ) : Prop :=
  ∃ f : Fin r → Fin t → (A →ₗ[F] F), ∀ x : Fin t → A,
    l (∏ i, x i) = ∑ j, ∏ i, f j i (x i)

theorem weighted {l : A →ₗ[F] F} (ht : 0 < t) (c : Fin r → F)
    (f : Fin r → Fin t → (A →ₗ[F] F))
    (h : ∀ x : Fin t → A, l (∏ i, x i) = ∑ j, c j * ∏ i, f j i (x i)) : Formula l t r := by
  cases t with
  | zero => omega
  | succ t =>
    refine ⟨fun j => Fin.cons (c j • f j 0) (fun i => f j i.succ),fun x => ?_⟩
    rw [h]
    simp [Fin.prod_univ_succ,mul_assoc]

/-- Extend a decomposition checked on the Cartesian product of bases by multilinearity. -/
theorem extend {l : A →ₗ[F] F} (ht : 0 < t)
    (b : Fin t → Basis (Fin 2) F A) (c : Fin r → F) (g : Fin r → Fin t → Fin 2 → F)
    (h : ∀ y : Fin t → Fin 2, l (∏ i, b i (y i)) = ∑ j, c j * ∏ i, g j i (y i)) :
    Formula l t r := by
  let f (j : Fin r) (i : Fin t) := (b i).constr F (g j i)
  refine weighted ht c f (fun x => ?_)
  let w (i) (k) := (b i).repr (x i) k
  have h1 : ∏ i, x i = ∑ y : Fin t → Fin 2,
      (∏ i, w i (y i)) • ∏ i, b i (y i) := by
    rw [show x = (fun i => ∑ k, w i k • b i k) from funext fun i => ((b i).sum_repr _).symm]
    rw [Fintype.prod_sum]
    simp only [prod_smul]
  rw [h1,map_sum]
  simp only [map_smul,smul_eq_mul,h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  have h2 (i) : f j i (x i) = ∑ k, w i k * g j i k := by
    conv_lhs => rw [← (b i).sum_repr (x i)]
    simp [f,w]
  simp only [h2,Fintype.prod_sum,mul_sum,prod_mul_distrib]
  exact sum_congr rfl (fun y _ => by ring)

variable [Fintype I] [DecidableEq I] {n : I → ℕ} {T : Tensor F n}
    {S : Finset I} {l : A →ₗ[F] F} {f : (i : I) → Fin (n i) → A}

omit [Fintype I] [DecidableEq I] in
/-- Index the selected factors in an arbitrary order. -/
theorem prod_selected {M : Type*} [CommMonoid M] (e : S ≃ Fin t) (v : I → M) :
    ∏ i ∈ S, v i = ∏ k, v (e.symm k) := by
  rw [prod_subtype S (fun i => Iff.rfl)]
  exact (e.symm.prod_comp (fun i => v i)).symm

theorem Chart.upper (C : Chart T S l f) (ht : #S = t) (h : Formula l t r) : ordinary T ≤ r := by
  obtain ⟨g,hg⟩ := h
  let e : S ≃ Fin t := equivFinOfCardEq ht
  let G (j : Fin r) (i : I) (v : Fin (n i)) :=
    if hi : i ∈ S then g j (e ⟨i,hi⟩) (f i v) else C.w i v
  refine CP.upper ⟨1,G,fun x => ?_⟩
  rw [C.eval,prod_selected e, hg (fun k => f (e.symm k) (x (e.symm k))),mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Pi.one_apply,one_mul,← prod_mul_prod_compl S,mul_comm]
  congr 1
  · rw [prod_selected e]
    exact prod_congr rfl (fun k _ => by simp [G,(e.symm k).property])
  exact prod_congr rfl (fun i hi => by simp [G,mem_compl.mp hi])

theorem Chart.lower (C : Chart T S l f) (ht : #S = t) (hs : 0 < t)
    (hd : finrank F A = 2)
    (hb : ∀ i ∈ S, ∃ p : Fin 2 → Fin (n i), LinearIndependent F (fun j => f i (p j)))
    (h : CP T r) : Formula l t r := by
  obtain ⟨c,g,hg⟩ := h
  let e : S ≃ Fin t := equivFinOfCardEq ht
  choose p hp using fun i : S => hb i i.property
  let b (k : Fin t) := Basis.mk (hp (e.symm k))
    ((hp (e.symm k)).span_eq_top_of_card_eq_finrank (by simp [hd])).ge
  let u (j : Fin r) := c j * ∏ i ∈ Sᶜ, g j i (C.z i)
  let v (j : Fin r) (k : Fin t) (a : Fin 2) := g j (e.symm k) (p (e.symm k) a)
  refine extend hs b u v (fun y => ?_)
  let x : Index n := fun i => if hi : i ∈ S then p ⟨i,hi⟩ (y (e ⟨i,hi⟩)) else C.z i
  have h1 : ∏ i ∈ S, f i (x i) = ∏ k, b k (y k) := by
    rw [prod_selected e]
    exact prod_congr rfl (fun k _ => by simp [b,x,(e.symm k).property])
  have hw : ∏ i ∈ Sᶜ, C.w i (x i) = 1 := by
    exact prod_eq_one (fun i hi => by simp [x,mem_compl.mp hi,C.one])
  have hx := C.eval x
  rw [hw,one_mul,h1] at hx
  rw [← hx,hg]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← prod_mul_prod_compl S,mul_comm (∏ i ∈ S, _),show u j = _ from rfl,mul_assoc]
  congr 1
  have he : ∏ i ∈ Sᶜ, g j i (x i) = ∏ i ∈ Sᶜ, g j i (C.z i) :=
    prod_congr rfl (fun i hi => by simp [x,mem_compl.mp hi])
  rw [he,prod_selected e]
  congr 1
  exact prod_congr rfl (fun k _ => by simp [v,x,(e.symm k).property])

end FlatteningRankSpectrum
