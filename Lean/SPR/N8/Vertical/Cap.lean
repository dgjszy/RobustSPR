import SPR.N8.Vertical.BoxBounds
import SPR.N8.Horizontal.Cap

/-!
# The compact left parameter and the adaptive and fixed prices
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

open Horizontal (mix cap factor loc location)

def v₀ := F.s/(F.k+F.s)

theorem vzero : F.v₀ = 1 / (1 + F.k / F.s) := by
  have := F.sp
  have := F.kp
  unfold v₀
  field_simp
  ring

theorem v_le : F.v₀ ≤ 1 := (div_le_one (add_pos F.kp F.sp)).mpr
  (le_add_of_nonneg_left F.kp.le)

theorem h_min : F.w ^ 2 < F.h := F.wf'.trans (mul_lt_of_lt_one_left F.hp F.ft)

def coeff := 1+F.a*F.k*F.η*F.τ
def expense (l v : ℝ) := (1+F.j*l/8)*(1-v)+l/8*v

theorem coeff_pos : 0 < F.coeff := by
  have := F.ap
  have := F.kp
  have := F.ep
  have := F.tp
  unfold coeff
  positivity

theorem left_test {l H : ℝ} (hl : 0 < l) (ht : l < 1)
    (he : H * ((1 - l) * (1 - F.a)) = ((1 - F.a * l) * (1 - F.η * l)) ^ 2) :
    mix l F.v₀ ^ 3 * mix l F.v₀ <
      H * cap F.k F.h l / F.coeff * F.expense l F.v₀ := by
  have h_0 := F.xp
  have h_1 := F.kp
  have h_2 := F.hp
  have h_3 := F.sp
  have h_4 := F.coeff_pos
  have ht₁ := sub_pos.mpr ht
  have ht₂ := sub_pos.mpr F.at'
  have h₁ : mix l F.v₀ = (1+F.x*l)/(1+F.x) := by
    unfold mix v₀ Scale.x
    field_simp
    ring
  have h₂ : F.expense l F.v₀ = (1+(F.x+F.j)*l/8)/(1+F.x) := by
    unfold expense v₀ Scale.x
    field_simp
    ring
  have hc := F.net hl.le ht
  rw [← he] at hc
  rw [h₁,h₂,cap,← pow_succ,show (3:ℕ)+1 = 4 by rfl]
  generalize 1+(F.x+F.j)*l/8 = c at hc ⊢
  field_simp
  apply lt_of_mul_lt_mul_left _ (mul_nonneg ht₁.le ht₂.le)
  unfold coeff
  convert hc using 1 <;> simp only [mul_left_comm,mul_comm,mul_assoc]

theorem adaptive (i : Bool) :
    let l := loc i F.a
    mix l F.v₀ ^ 3 * mix l F.v₀ <
      Horizontal.factor i * l * (1 - F.η * l) ^ 2 * cap F.k F.h l / F.coeff * F.expense l F.v₀ := by
  obtain ⟨hl,ht,he⟩ := location F.at' i
  apply F.left_test hl ht
  rw [mul_pow,← he]
  ac_rfl

end Full

end
end SPR.N8.Vertical
