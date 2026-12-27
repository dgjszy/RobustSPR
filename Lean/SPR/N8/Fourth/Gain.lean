import SPR.N8.Fourth.Coordinates
import SPR.N8.Fourth.Monotone

/-!
# A strict charge independent of the remote roots
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

def plus (x : ℝ) := x/(1+x)
def debt (x : ℝ) := x/(1-x)
def unit (x y : ℝ) := x/(1+x*y)

namespace Window
variable (F : Window)

def a := F.k*F.r
def cost := 2*plus (F.a*F.V)+plus F.B+debt F.U
def G := 1-F.cost
def m := 2*unit F.a F.V+unit F.t F.V+F.x/(1-F.U)

theorem a_pos : 0 < F.a := mul_pos F.kp F.rp
theorem mp : 0 < F.m := by
  have := F.a_pos
  have := F.tp
  have := F.xp
  have := F.vp
  have := sub_pos.mpr F.ut
  unfold m unit
  positivity

theorem mv : F.V * F.m = F.cost := by
  unfold m cost unit plus debt
  rw [← F.tv,← F.xv]
  ring

theorem charge :
    1 / (1 + F.C) + 2 * plus F.B + debt F.U < 2 / (1 + F.A) - 1 / (1 + F.P) := by
  have hp := F.bp
  have hu := sub_pos.mpr F.ut
  have hb : plus F.B = 1-1/(1+F.B) := by unfold plus; field_simp; ring
  have he : debt F.U = 1/(1-F.U)-1 := by unfold debt; field_simp; ring
  rw [hb,he]
  linear_combination F.endpt

theorem small_angle : 1 + F.A < 2 * (1 + F.P) := by
  have hc := F.cp
  have hp := F.bp
  have hu := F.up
  have ht := sub_pos.mpr F.ut
  have he : 1/(1+F.P) < 2/(1+F.A) := by
    apply sub_pos.mp
    exact lt_trans (by unfold plus debt; positivity) F.charge
  have := F.pp
  have := F.ap
  field_simp at he
  simpa only [mul_comm (1+F.P)] using he

theorem gain : 1 / (1 + F.C) < F.G := by
  have hf : F.κ*F.r*F.V*F.P = F.A*F.B := by rw [mul_right_comm,F.angle,mul_assoc,F.tv]
  have hb := mul_pos F.a_pos F.vp
  have he := shrink F.pp F.bp F.bP F.pa F.small_angle hf hb
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right F.kp'.le F.rp.le) F.vp.le)
  have hp := F.bp
  have h₁ : plus F.B = 1-1/(1+F.B) := by unfold plus; field_simp; ring
  have h₂ : plus (F.a*F.V) = 1-1/(1+F.a*F.V) := by unfold plus; field_simp; ring
  have ht := F.charge.trans_le he
  unfold G cost
  rw [h₁,h₂]
  rw [h₁] at ht
  linear_combination ht

theorem gp : 0 < F.G := (one_div_pos.mpr (add_pos one_pos F.cp)).trans F.gain

theorem low : F.cost < 1 := sub_pos.mp F.gp

theorem tight : F.a * F.V < 1 := by
  have := F.bp
  have := F.up
  have := sub_pos.mpr F.ut
  have hh : 2*plus (F.a*F.V) < 1 := by
    have hb : 0 < plus F.B := by unfold plus; positivity
    have hu : 0 < debt F.U := by unfold debt; positivity
    have he := F.low
    unfold cost at he
    linarith only [hb,hu,he]
  have := mul_pos F.a_pos F.vp
  unfold plus at hh
  field_simp at hh
  linarith only [hh]

theorem budget : F.V / (F.C + F.V) < F.G / (F.m + F.G) := by
  have h := F.gain
  have := F.cp
  rw [div_lt_iff₀ (by positivity)] at h
  have := F.mp
  have := F.gp
  have := F.vp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have he : F.G = 1-F.V*F.m := by rw [F.mv]; rfl
  linarith only [h,he]

end Window

end
end SPR.N8.Fourth
