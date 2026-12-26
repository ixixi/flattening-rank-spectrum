module

public import FlatteningRankSpectrum.Pivot

/-! A one-coordinate change of basis shortens a pair of independent columns.
Only the existence of an active axis is required. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum

open TensorFlatteningTests TensorFlatteningTests.Sufficiency Function Finset
variable {I F : Type*} [Field F] [DecidableEq I] {n : I → ℕ} {T : Tensor F n}

def shear (T : Tensor F n) (k : I) (a b : Fin (n k)) : Tensor F n :=
  fun x => if x k = a then T x + T (update x k b) else T x

def det (T : Tensor F n) (i : I) (p q : Fin (n i)) (x y : Index n) :=
  T (update x i p)*T (update y i q) - T (update y i p)*T (update x i q)

variable [Fintype I]

theorem Bounded.shear_preserves (h : Bounded T) (k : I) (a b : Fin (n k)) :
    Bounded (shear T k a b) := by
  have left (c : I → Bool) (hc : c k = true) (z : Index n) :
      (flat (shear T k a b) c).rank ≤ 2 := by
    let L : Matrix (Index n) (Index n) F := Matrix.of fun x y =>
      (if y = x then 1 else 0) + (if x k = a then if y = update x k b then 1 else 0 else 0)
    have eq : padded (shear T k a b) c = L * padded T c := by
      ext x y
      have hu : update (stitch c x y) k b = stitch c (update x k b) y := by
        funext r
        by_cases hr : r = k
        · subst r; simp [stitch,hc]
        simp [stitch,hr]
      have hx : stitch c x y k = x k := by simp [stitch,hc]
      by_cases hk : x k = a <;>
        simp [L,Matrix.mul_apply,add_mul,sum_add_distrib,padded,shear,hu,hx,hk,ite_mul]
    rw [← rank_padded _ _ z,eq]
    apply (Matrix.rank_mul_le_right _ _).trans
    rw [rank_padded _ _ z]
    exact h c
  intro d
  by_cases h0 : T = 0
  · have e : shear T k a b = 0 := by ext; simp [shear,h0]
    rw [e]
    exact (show (flat (0 : Tensor F n) d).rank = 0 from Matrix.rank_zero).le.trans (by decide)
  obtain ⟨z,_⟩ := Function.ne_iff.mp h0
  cases e : d k
  · rw [← rank_flip _ _ z]
    exact left _ (by simp [e]) z
  exact left d e z

/-- Recover a product presentation before the shear by subtracting in the algebra. -/
theorem unshear {k : I} {a b : Fin (n k)} (hab : a ≠ b) (h : Model (shear T k a b)) :
    Model T := by
  obtain ⟨s,t,f,hf⟩ := h
  let g (v : Fin (n k)) := if v = a then f k v - f k b else f k v
  let A := update f k g
  refine ⟨s,t,A,fun x => ?_⟩
  let P := ∏ l ∈ univ.erase k, f l (x l)
  have hx : T x = (g (x k) * P).im := by
    have he := hf x
    have hb := hf (update x k b)
    rw [← mul_prod_erase _ _ (mem_univ k)] at he hb
    have hr : (∏ l ∈ univ.erase k, f l (update x k b l)) = P :=
      prod_congr rfl (fun l hl => by simp [(mem_erase.mp hl).1])
    rw [hr, update_self] at hb
    simp only [shear,update_self,ite_eq_right hab.symm] at hb
    by_cases hk : x k = a
    · simp only [shear,ite_eq_left hk] at he
      simp only [g,ite_eq_left hk,sub_mul,QuadraticAlgebra.im_sub]
      exact eq_sub_of_add_eq (hb ▸ he)
    simpa only [shear,ite_eq_right hk,g,P] using he
  rw [hx,← mul_prod_erase _ _ (mem_univ k),show A k = g from update_self ..]
  have hr : (∏ l ∈ univ.erase k, A l (x l)) = P :=
    prod_congr rfl (fun l hl => by simp [A,(mem_erase.mp hl).1])
  rw [hr]

theorem columns (i : I) (hi : Active T i) :
    ∃ p q x y, det T i p q x y ≠ 0 := by
  by_contra! h
  obtain ⟨z,hz⟩ := Function.ne_iff.mp (active_nonzero hi)
  change T z ≠ 0 at hz
  have hs : Separated (axis i) T := by
    refine ⟨fun x => T (update z i (x i)) / T z, fun y => T (update y i (z i)),fun x y => ?_⟩
    have he : stitch (axis i) x y = update y i (x i) := by
      funext k
      by_cases hk : k = i
      · subst k; simp [stitch,axis]
      simp [stitch,axis,hk]
    rw [he,div_mul_eq_mul_div,eq_div_iff hz]
    have hd := h (x i) (z i) y z
    simp only [det, update_eq_self, sub_eq_zero] at hd
    exact hd
  exact absurd ((rank_le_one_iff z).mpr hs) (by unfold Active at hi; omega)

theorem shorten (i : I) (p q : Fin (n i)) (S : Finset I) (si : i ∉ S)
    (h : Bounded T) (x y : Index n) (hd : det T i p q x y ≠ 0)
    (hs : ∀ l, l ≠ i → l ∉ S → x l = y l) : Model T := by
  induction S using Finset.induction_on generalizing T x y with
  | empty =>
    have hu (v) : update x i v = update y i v := by
      funext l
      by_cases hl : l = i
      · subst l; simp
      simp [hl,hs l hl (by simp)]
    exact (hd (by simp [det,hu])).elim
  | @insert k S hk ih =>
    have ki : k ≠ i := by grind
    have hi : i ∉ S := by grind
    have ho (l : I) (li : l ≠ i) (lk : l ≠ k) (ls : l ∉ S) := hs l li (by simp [lk,ls])
    by_cases he : x k = y k
    · exact ih hi h x y hd (fun l li ls => by
        by_cases lk : l = k
        · subst l; exact he
        exact ho l li lk ls)
    let u := update x k (y k)
    let v := update y k (x k)
    have av (l) (li : l ≠ i) (ls : l ∉ S) : x l = v l := by
      by_cases lk : l = k
      · subst l; simp [v]
      simp [v,lk,ho l li lk ls]
    by_cases h1 : det T i p q u y ≠ 0
    · exact ih hi h u y h1 (fun l li ls => by
        by_cases lk : l = k
        · subst l; simp [u]
        simp [u,lk,ho l li lk ls])
    by_cases h2 : det T i p q x v ≠ 0
    · exact ih hi h x v h2 av
    by_cases hp : det T i p q x u ≠ 0
    · exact Pivot.model ⟨i,k,ki.symm,p,q,x,u,fun l _ lk => by simp [u,lk],hp⟩ h
    push Not at h1 h2 hp
    have h3 : det T i p q u v = 0 := by
      apply mul_left_cancel₀ hd
      unfold det at *
      linear_combination
        (T (update y i p)*T (update v i q) - T (update v i p)*T (update y i q)) * hp +
        (T (update u i p)*T (update y i q) - T (update y i p)*T (update u i q)) * h2
    let B := shear T k (x k) (y k)
    have e1 (a) : B (update x i a) = T (update x i a) + T (update u i a) := by
      simp [B,shear,ki,u,update_comm ki.symm]
    have e2 (a) : B (update v i a) = T (update v i a) + T (update y i a) := by
      simp [B,shear,ki,v,update_comm ki.symm]
    have h4 : det B i p q x v ≠ 0 := by
      have eq : det B i p q x v = det T i p q x y := by
        simp only [det,e1,e2] at *
        linear_combination h1 + h2 + h3
      rwa [eq]
    exact unshear he (ih hi (h.shear_preserves k _ _) x v h4 av)

theorem normal (h : Bounded T) {i : I} (hi : Active T i) : Model T := by
  obtain ⟨p,q,x,y,hd⟩ := columns i hi
  exact shorten i p q (univ.erase i) (by simp) h x y hd (by simp; grind)

end FlatteningRankSpectrum
