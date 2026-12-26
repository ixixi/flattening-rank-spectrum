module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! A two-dimensional space of transitions containing the identity. -/

@[expose] public section
noncomputable section
namespace FlatteningRankSpectrum

variable {F : Type*} [Field F]

/-- Coordinates of an endomorphism on column vectors. -/
structure Block (F : Type*) where
  a : F
  b : F
  c : F
  d : F

def act (H : Block F) (v : F × F) : F × F :=
  (H.a * v.1 + H.b * v.2, H.c * v.1 + H.d * v.2)

def scalar (H : Block F) : Prop := H.b = 0 ∧ H.c = 0 ∧ H.a = H.d

def inPlane (H M : Block F) : Prop :=
  ∃ r s : F, M.a = r + s*H.a ∧ M.b = s*H.b ∧ M.c = s*H.c ∧ M.d = r + s*H.d

theorem cyclic (H : Block F) (h : ¬ scalar H) :
    ∃ p q : F, p * (p*H.b + q*H.d) - q * (p*H.a + q*H.c) ≠ 0 := by
  by_contra! he
  have hb : H.b = 0 := by simpa using he 1 0
  have hc : H.c = 0 := by simpa using he 0 1
  exact h ⟨hb,hc,by simpa [hb,hc,sub_eq_zero,eq_comm] using he 1 1⟩

/-- Conjugate the whole plane and realize each output row via the same pairing. -/
theorem plane_model (H : Block F) (h : ¬ scalar H) :
    ∃ a b : F, ∃ φ : (F × F) →ₗ[F] QuadraticAlgebra F a b,
      (∀ v, act H (act H v) = a • v + b • act H v) ∧
      (∀ (M : Block F) (r s : F), M.a = r + s*H.a → M.b = s*H.b →
        M.c = s*H.c → M.d = r + s*H.d → ∀ v,
        φ (act M v) = (⟨r,s⟩ : QuadraticAlgebra F a b) * φ v) ∧
      (∀ r s : F, ∃ l : QuadraticAlgebra F a b, ∀ v,
        (l * φ v).im = r * v.1 + s * v.2) := by
  obtain ⟨p,q,hn⟩ := cyclic H h
  let a := H.b*H.c - H.a*H.d
  let b := H.a + H.d
  let f (v : F × F) := p*v.1 + q*v.2
  let φ : (F × F) →ₗ[F] QuadraticAlgebra F a b :=
    { toFun := fun v => ⟨f (act H v) - b*f v, f v⟩
      map_add' := by
        intro v w
        apply QuadraticAlgebra.ext <;> simp [act,f] <;> ring
      map_smul' := by
        intro c v
        apply QuadraticAlgebra.ext <;> simp [act,f] <;> ring }
  have hφ (v) : φ v = ⟨f (act H v) - b*f v, f v⟩ := rfl
  refine ⟨a,b,φ,?_,?_,?_⟩
  · intro v
    apply Prod.ext <;> simp [act,a,b] <;> ring
  · intro M r s h1 h2 h3 h4 v
    apply QuadraticAlgebra.ext <;>
      simp only [hφ,f,act,a,b,h1,h2,h3,h4,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
      ring
  · intro r s
    let Δ := p * (p*H.b + q*H.d) - q * (p*H.a + q*H.c)
    refine ⟨⟨(r*(p*H.b + q*H.d)-s*(p*H.a + q*H.c))/Δ, (p*s-q*r)/Δ⟩,fun v => ?_⟩
    simp only [hφ,f,act,a,b,QuadraticAlgebra.im_mul,Δ]
    field_simp
    ring

end FlatteningRankSpectrum
