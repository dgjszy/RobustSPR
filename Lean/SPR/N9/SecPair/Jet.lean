import SPR.N9.PairCone.Extra
import Mathlib.Algebra.DualNumber

/-!
# Two first-order jets at distinct abscissas
-/
namespace SPR.N9.SecPair
noncomputable section

abbrev Jet := Bool → DualNumber ℝ

def const (c : ℝ) : Jet := fun _ => TrivSqZeroExt.inl c
def val (F : Jet) (i : Bool) := (F i).fst
def dot (F : Jet) (i : Bool) := (F i).snd

@[simp] theorem val_const (c : ℝ) (i : Bool) : val (const c) i = c := rfl
@[simp] theorem dot_const (c : ℝ) (i : Bool) : dot (const c) i = 0 := rfl

variable (F G : Jet) (i : Bool)
@[simp] theorem val_one : val 1 i = 1 := rfl
@[simp] theorem val_zero : val 0 i = 0 := rfl
@[simp] theorem val_add : val (F+G) i = val F i + val G i := rfl
@[simp] theorem val_sub : val (F-G) i = val F i - val G i := rfl
@[simp] theorem val_neg : val (-F) i = -val F i := rfl
@[simp] theorem val_mul : val (F*G) i = val F i * val G i := rfl
@[simp] theorem val_inv : val F⁻¹ i = (val F i)⁻¹ := rfl
@[simp] theorem dot_one : dot 1 i = 0 := rfl
@[simp] theorem dot_zero : dot 0 i = 0 := rfl
@[simp] theorem dot_add : dot (F+G) i = dot F i + dot G i := rfl
@[simp] theorem dot_sub : dot (F-G) i = dot F i - dot G i := rfl
@[simp] theorem dot_neg : dot (-F) i = -dot F i := rfl
theorem dot_mul : dot (F*G) i = val F i * dot G i + dot F i * val G i := by
  exact DualNumber.snd_mul _ _
theorem dot_inv : dot F⁻¹ i = -((val F i)⁻¹ * dot F i * (val F i)⁻¹) := by
  rfl

@[ext] theorem ext {F G : Jet} (h : ∀ i, val F i = val G i)
    (k : ∀ i, dot F i = dot G i) : F = G := by
  funext i
  exact TrivSqZeroExt.ext (h i) (k i)

theorem cancel {F : Jet} (h : ∀ i, val F i ≠ 0) : F * F⁻¹ = 1 := by
  apply ext
  · intro i
    exact mul_inv_cancel₀ (h i)
  · intro i
    rw [dot_mul,dot_inv,val_inv,dot_one]
    have := h i
    field_simp
    ring

end
end SPR.N9.SecPair
