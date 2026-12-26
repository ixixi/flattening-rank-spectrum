module

public import FlatteningRankSpectrum.Algebra
public import TensorFlatteningTests.Active
public import TensorFlatteningTests.Span

/-! From a single invertible coordinate slice to a product in a quadratic algebra. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum

open TensorFlatteningTests TensorFlatteningTests.Sufficiency Function Finset
variable {I F : Type*} [Field F] {n : I → ℕ} {T : Tensor F n}

def Bounded [Fintype I] [DecidableEq I] (T : Tensor F n) : Prop := ∀ c, (flat T c).rank ≤ 2

def Model (T : Tensor F n) [Fintype I] : Prop :=
  ∃ a b : F, ∃ f : (i : I) → Fin (n i) → QuadraticAlgebra F a b,
    ∀ x, T x = (∏ i, f i (x i)).im

variable [DecidableEq I]

/-- Two independent columns in a singleton cut, differing on only one other axis. -/
structure Pivot (T : Tensor F n) where
  i : I
  j : I
  ij : i ≠ j
  p : Fin (n i)
  q : Fin (n i)
  z : Index n
  y : Index n
  agree : ∀ k, k ≠ i → k ≠ j → z k = y k
  minor : T (update z i p)*T (update y i q) - T (update y i p)*T (update z i q) ≠ 0

namespace Pivot

variable (P : Pivot T)

def mid (k : I) := decide (k ≠ P.i ∧ k ≠ P.j)
def row (w : Index n) (a : Fin (n P.i)) (x : Index n) :=
  padded T P.mid w (update x P.i a)
def u (x : Index n) := (T (update x P.i P.p), T (update x P.i P.q))
def Δ := (P.u P.z).1*(P.u P.y).2 - (P.u P.y).1*(P.u P.z).2
def first (w : Index n) (a : Fin (n P.i)) :=
  (P.row w a P.z*(P.u P.y).2 - P.row w a P.y*(P.u P.z).2) / P.Δ
def second (w : Index n) (a : Fin (n P.i)) :=
  ((P.u P.z).1*P.row w a P.y - (P.u P.y).1*P.row w a P.z) / P.Δ
def step (w : Index n) : Block F :=
  ⟨P.first w P.p,P.second w P.p,P.first w P.q,P.second w P.q⟩

theorem base {x : Index n} (hx : ∀ k, k ≠ P.i → k ≠ P.j → P.z k = x k)
    (a : Fin (n P.i)) : P.row P.z a x = T (update x P.i a) := by
  change T (stitch P.mid _ _) = _
  congr 1
  funext k
  by_cases hi : k = P.i
  · simp [stitch,mid,hi]
  by_cases hj : k = P.j
  · simp [stitch,mid,hj]
  simp [stitch,mid,hi,hj,hx k hi hj]

theorem identity : (P.step P.z).a = 1 ∧ (P.step P.z).b = 0 ∧
    (P.step P.z).c = 0 ∧ (P.step P.z).d = 1 := by
  have hn : P.Δ ≠ 0 := P.minor
  simp only [step,first,second,P.base (x := P.z) (fun _ _ _ => rfl), P.base P.agree,
    Δ,u]
  simp only [Δ,u] at hn
  field_simp
  simp

theorem step_linear (w t : Index n) (r s : F) (h : ∀ x,
    padded T P.mid w x = r*padded T P.mid P.z x + s*padded T P.mid t x) :
    let M := P.step w
    let H := P.step t
    M.a = r+s*H.a ∧ M.b = s*H.b ∧ M.c = s*H.c ∧ M.d = r+s*H.d := by
  have hr (a) (x) : P.row w a x = r*P.row P.z a x + s*P.row t a x := h _
  have hf (a) : P.first w a = r*P.first P.z a + s*P.first t a := by
    simp only [first,hr]; ring
  have hg (a) : P.second w a = r*P.second P.z a + s*P.second t a := by
    simp only [second,hr]; ring
  have hi := P.identity
  simp only [step] at hi
  simp only [step,hf,hg,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,mul_one,mul_zero,zero_add,and_self]

variable [Fintype I]

theorem plane (h : Bounded T) : ∃ H : Block F, ¬ scalar H ∧ ∀ w, inPlane H (P.step w) := by
  by_cases h0 : ∀ w, scalar (P.step w)
  · refine ⟨⟨0,0,0,1⟩,by simp [scalar],fun w => ?_⟩
    obtain ⟨hb,hc,ha⟩ := h0 w
    exact ⟨(P.step w).a,0,by simp [hb,hc,ha]⟩
  push Not at h0
  obtain ⟨t,ht⟩ := h0
  have nz : ∃ x, padded T P.mid P.z x ≠ 0 := by
    by_contra! hz
    have hm (a) : T (update P.z P.i a) = 0 := by
      rw [← P.base (fun _ _ _ => rfl)]; exact hz _
    exact P.minor (by simp [hm])
  obtain ⟨x,hx⟩ := nz
  have hn : ¬ ∃ r : F, ∀ y, padded T P.mid t y = r*padded T P.mid P.z y := by
    rintro ⟨r,hr⟩
    obtain ⟨ha,hb,hc,hd⟩ := P.step_linear t t r 0 (fun y => by simp [hr y])
    simp only [zero_mul,add_zero] at ha hb hc hd
    exact ht (by simp [scalar,ha,hb,hc,hd])
  refine ⟨P.step t,ht,fun w => ?_⟩
  obtain ⟨r,s,e⟩ := rank_two_span (padded T P.mid) (by rw [rank_padded _ _ P.z]; exact h _)
    P.z t x hx hn w
  exact ⟨r,s,P.step_linear w t r s e⟩

theorem transition (h : Bounded T) (d : I → Bool) (di : d P.i = true) (dj : d P.j = false)
    (w t : Index n) (a : Fin (n P.i)) :
    T (update (stitch d w t) P.i a) =
      P.first (stitch d w P.z) a * (P.u (stitch d P.z t)).1 +
      P.second (stitch d w P.z) a * (P.u (stitch d P.z t)).2 := by
  let A := padded T d
  have left (x y : Index n) (b) : A (update x P.i b) y = T (update (stitch d x y) P.i b) := by
    change T _ = T _
    congr 1
    funext k
    by_cases hi : k = P.i
    · subst k; simp [stitch,di]
    simp [stitch,hi]
  have e (x : Index n) (hx : ∀ k, k ≠ P.i → k ≠ P.j → P.z k = x k)
      (b) : A (update P.z P.i b) x = T (update x P.i b) := by
    rw [left]
    congr 1
    funext k
    by_cases hi : k = P.i
    · subst k; simp
    by_cases hj : k = P.j
    · subst k; simp [stitch,hi,dj]
    simp [stitch,hi,hx k hi hj]
  have g (x : Index n) (hx : ∀ k, k ≠ P.i → k ≠ P.j → P.z k = x k) :
      A (update w P.i a) x = P.row (stitch d w P.z) a x := by
    change T _ = T _
    congr 1
    funext k
    by_cases hi : k = P.i
    · subst k; simp [stitch,mid,di]
    by_cases hj : k = P.j
    · subst k; simp [stitch,mid,dj,hi]
    simp [stitch,mid,hi,hj,hx k hi hj]
  have ez := e P.z (fun _ _ _ => rfl)
  have ey := e P.y P.agree
  have eq := interpolate A (by unfold A; rw [rank_padded _ _ P.z]; exact h _)
    (update P.z P.i P.p) (update P.z P.i P.q) (update w P.i a) P.z P.y
    (by simp only [ez,ey]; exact P.minor) t
  rw [ez,ey,ez,ey,g _ (fun _ _ _ => rfl),g _ P.agree,left,left,left] at eq
  exact eq

theorem output (h : Bounded T) (x : Index n) :
    T x = P.first P.z (x P.i) * (P.u x).1 + P.second P.z (x P.i) * (P.u x).2 := by
  have he := P.transition h (axis P.i) (by simp [axis]) (by simp [axis,P.ij.symm]) P.z x (x P.i)
  have hu (a) : update (stitch (axis P.i) P.z x) P.i a = update x P.i a := by
    funext k
    by_cases hi : k = P.i
    · subst k; simp
    simp [hi,stitch,axis]
  simpa only [u,hu,update_eq_self,stitch_self] using he

theorem factor (h : Bounded T) (k : I) (hi : k ≠ P.i) (hj : k ≠ P.j) (x : Index n) :
    P.u x = act (P.step (update P.z k (x k))) (P.u (update x k (P.z k))) := by
  let d := fun l => decide (l = P.i ∨ l = k)
  let w := update P.z k (x k)
  have he (a) := P.transition h d (by simp [d]) (by simp [d,P.ij.symm,hj.symm]) w x a
  have hw : stitch d w P.z = w := by
    funext l
    by_cases hl : l = k
    · subst l; simp [d,stitch]
    simp [w,d,stitch,hl]
  have h1 (a) : update (stitch d w x) P.i a = update x P.i a := by
    funext l
    by_cases hl : l = P.i
    · subst l; simp
    by_cases hk : l = k
    · subst l; simp [w,d,stitch,hi]
    simp [d,stitch,hl,hk]
  have h2 (a) : update (stitch d P.z x) P.i a = update (update x k (P.z k)) P.i a := by
    funext l
    by_cases hl : l = P.i
    · subst l; simp
    by_cases hk : l = k
    · subst l; simp [d,stitch,hi]
    simp [d,stitch,hl,hk]
  simp only [hw,h1,u,h2] at he
  exact Prod.ext (he P.p) (he P.q)

end Pivot

/-- A product over the coordinates that can be reset independently. -/
theorem reset {A : Type*} [CommMonoid A] (U : Index n → A)
    (g : (k : I) → Fin (n k) → A) (z x : Index n) (S : Finset I)
    (hf : ∀ k ∈ S, ∀ t, U t = g k (t k) * U (update t k (z k))) :
    U x = (∏ k ∈ S, g k (x k)) * U (fun k => if k ∈ S then z k else x k) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert k S hk ih =>
    rw [hf k (mem_insert_self _ _) x,ih _ (fun l hl => hf l (mem_insert_of_mem hl)),prod_insert hk,
      mul_assoc]
    congr 1
    have eq : (fun l => if l ∈ S then z l else update x k (z k) l) =
        (fun l => if l ∈ insert k S then z l else x l) := by
      funext l
      by_cases e : l = k
      · subst l; simp [hk]
      simp [e]
    rw [eq]
    congr 1
    exact prod_congr rfl (fun l hl => by simp [show l ≠ k by grind])

theorem Pivot.model [Fintype I] (P : Pivot T) (h : Bounded T) : Model T := by
  obtain ⟨H,hH,hp⟩ := P.plane h
  obtain ⟨a,b,φ,_,he,hL⟩ := plane_model H hH
  have hu (M : Block F) (hM : inPlane H M) :
      ∃ u : QuadraticAlgebra F a b, ∀ v, φ (act M v) = u * φ v := by
    obtain ⟨r,s,h1,h2,h3,h4⟩ := hM
    exact ⟨⟨r,s⟩,he M r s h1 h2 h3 h4⟩
  choose g hg using fun k (v : Fin (n k)) => hu _ (hp (update P.z k v))
  choose L hL using fun v => hL (P.first P.z v) (P.second P.z v)
  let R (v : Fin (n P.j)) := φ (P.u (update P.z P.j v))
  let f : (k : I) → Fin (n k) → QuadraticAlgebra F a b := fun k =>
    if hi : k = P.i then hi.symm ▸ L else if hj : k = P.j then hj.symm ▸ R else g k
  refine ⟨a,b,f,fun x => ?_⟩
  let S := (univ.erase P.i).erase P.j
  have hf (k : I) (hk : k ∈ S) (t : Index n) :
      φ (P.u t) = f k (t k) * φ (P.u (update t k (P.z k))) := by
    obtain ⟨hj,hi⟩ := mem_erase.mp hk
    have ni := (mem_erase.mp hi).1
    rw [P.factor h k ni hj t, hg]
    simp [f,ni,hj]
  have ht := reset (fun t => φ (P.u t)) f P.z x S hf
  have hr (v) : update (fun k => if k ∈ S then P.z k else x k) P.i v =
      update (update P.z P.j (x P.j)) P.i v := by
    funext k
    by_cases hi : k = P.i
    · subst k; simp
    by_cases hj : k = P.j
    · subst k; simp [hi,S]
    simp [hi,hj,S]
  have hd : φ (P.u x) = (∏ k ∈ S, f k (x k)) * R (x P.j) := by
    simpa only [Pivot.u,hr,R] using ht
  have fi : f P.i = L := by simp [f]
  have fj : f P.j = R := by simp [f,P.ij.symm]
  rw [← mul_prod_erase _ _ (mem_univ P.i),← prod_erase_mul _ _ (show P.j ∈ univ.erase P.i by
    simp [P.ij.symm]),fi,fj,← hd,hL]
  exact P.output h x

end FlatteningRankSpectrum
