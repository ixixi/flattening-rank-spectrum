module

public import FlatteningRankSpectrum.Transport

/-! Product formulas with a square-zero element. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum
open QuadraticAlgebra
variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {l : A →ₗ[F] F} {t r : ℕ}

/-- Contraction at an element fixing the square-zero element shortens every formula. -/
theorem nil_lower (e : A) (he : e*e = 0) (hl : l e ≠ 0) (h : Formula l t r) : t ≤ r := by
  induction t generalizing r l with
  | zero => omega
  | succ t ih =>
    obtain ⟨f,hf⟩ := h
    have ex : ∃ j, f j 0 e ≠ 0 := by
      by_contra! hn
      exact hl (by simpa [Fin.prod_univ_succ,hn] using hf (Fin.cons e (fun _ => 1)))
    obtain ⟨j,hj⟩ := ex
    cases r with
    | zero => exact Fin.elim0 j
    | succ r =>
      apply Nat.succ_le_succ
      by_cases ht : t = 0
      · omega
      let a := 1 - (f j 0 1 / f j 0 e) • e
      have ha : f j 0 a = 0 := by simp [a,div_mul_cancel₀ _ hj]
      let L := l.comp (LinearMap.mul F A a)
      have hL : L e ≠ 0 := by simpa [L,a,sub_mul,smul_mul_assoc,he]
      refine ih hL (weighted (Nat.pos_of_ne_zero ht) (fun k : Fin r => f (j.succAbove k) 0 a)
        (fun k i => f (j.succAbove k) i.succ) (fun x => ?_))
      have hx := hf (Fin.cons a x)
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] at hx
      change l (a * ∏ i, x i) = _
      rw [hx]
      symm
      apply Fintype.sum_of_injective j.succAbove Fin.succAbove_right_injective
      · intro k hk
        have eq : k = j := by simpa using hk
        rw [eq,ha,zero_mul]
      exact fun _ => rfl

theorem leibniz_upper (u : A →ₐ[F] F) (v : A →ₗ[F] F)
    (h : ∀ x y, l (x*y) = u x * l y + v x * u y) (t : ℕ) :
    Formula l (t+1) (t+1) := by
  induction t with
  | zero => exact ⟨fun _ _ => l, fun x => by simp⟩
  | succ t ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨Fin.cons (Fin.cons v (fun _ => u.toLinearMap))
      (fun j => Fin.cons u.toLinearMap (f j)),fun x => ?_⟩
    simp only [Fin.sum_univ_succ (n := t+1),Fin.prod_univ_succ (n := t+1),Fin.cons_zero,Fin.cons_succ,
      AlgHom.toLinearMap_apply]
    rw [h,hf (fun i => x i.succ), map_prod,Finset.mul_sum,add_comm]

variable {a b z : F}

/-- Evaluation at a root of X²-bX-a. -/
def ev (hz : z^2 = a + b*z) : QuadraticAlgebra F a b →ₐ[F] F :=
  lift ⟨z, by simpa [sq] using hz⟩

theorem ev_apply (hz : z^2 = a + b*z) (x : QuadraticAlgebra F a b) :
    ev hz x = x.re + x.im*z := by simp [ev]

def eps (a b z : F) : QuadraticAlgebra F a b := ⟨-z,1⟩

theorem eps_sq (hz : z^2 = a + b*z) (hb : b = z+z) :
    eps a b z * eps a b z = 0 := by
  subst b
  apply QuadraticAlgebra.ext <;> simp [eps]
  · linear_combination -hz

theorem dual_expand (hz : z^2 = a + b*z) (x : QuadraticAlgebra F a b) :
    x = (ev hz x) • (1 : QuadraticAlgebra F a b) + x.im • eps a b z := by
  apply QuadraticAlgebra.ext <;> simp [eps,ev_apply]

theorem dual_upper (hz : z^2 = a + b*z) (hb : b = z+z) (L : QuadraticAlgebra F a b →ₗ[F] F)
    (t : ℕ) : Formula L (t+1) (t+1) := by
  refine leibniz_upper (ev hz) (L (eps a b z) • imₗ a b) ?_ t
  intro x y
  have he : eps a b z * y = ev hz y • eps a b z := by
    conv_lhs => rw [dual_expand hz y]
    rw [mul_add,mul_smul_comm,mul_smul_comm,eps_sq hz hb,mul_one,smul_zero,add_zero]
  conv_lhs => rw [dual_expand hz x]
  rw [add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,he]
  simp [imₗ]
  ring

theorem dual_one (hz : z^2 = a + b*z) {L : QuadraticAlgebra F a b →ₗ[F] F}
    (he : L (eps a b z) = 0) (ht : 0 < t) : Formula L t 1 := by
  refine weighted ht (fun _ => L 1) (fun _ _ => (ev hz).toLinearMap) (fun x => ?_)
  conv_lhs => rw [dual_expand hz (∏ i, x i)]
  simp [he,map_prod,mul_comm]

theorem split_upper {w : F} (hz : z^2 = a + b*z) (hw : w^2 = a + b*w)
    (hne : z ≠ w) (L : QuadraticAlgebra F a b →ₗ[F] F) (ht : 0 < t) : Formula L t 2 := by
  let e := (z-w)⁻¹ • eps a b w
  let g := (w-z)⁻¹ • eps a b z
  have h (x : QuadraticAlgebra F a b) : x = ev hz x • e + ev hw x • g := by
    have hwz := hne.symm
    apply QuadraticAlgebra.ext <;> simp [e,g,eps,ev_apply] <;> field_simp <;> ring
  refine weighted ht ![L e,L g] (fun j _ => ![(ev hz).toLinearMap,(ev hw).toLinearMap] j)
    (fun x => ?_)
  conv_lhs => rw [h (∏ i, x i)]
  simp [Fin.sum_univ_two,map_prod,mul_comm]

end FlatteningRankSpectrum
