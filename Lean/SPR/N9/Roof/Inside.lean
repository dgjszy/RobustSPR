import SPR.N9.Roof.Account

/-!
# Rescaling the internal charge into the five coordinates
-/

namespace SPR.N9.Roof

noncomputable section

open SPR.N8.Horizontal

def allotted (F : Frame) (J y : ℝ) :=
  2 * (F.f + F.h + F.k * (1 + F.u * F.v) + F.s / 2) * y * (y + F.h) *
    (y + (F.s + J) / 2) * (y + F.s) ^ 4

def checkpoint (F : Frame) (J y : ℝ) : Prop :=
  F.square y 1 ≤ F.ceiling y 1 * ((y + F.s) / y) + allotted F J y

theorem inside (F : Scale) (hc : checkpoint F.toFrame F.J (F.k + F.s)) :
    Interior F := by
  unfold checkpoint at hc
  have h_0 := F.kp
  have h_1 := F.wp
  have h_2 := F.sp
  have h_3 := F.ep
  have h_4 := F.ap
  have h_5 := F.hp
  have h_6 := F.fp
  let y := F.k+F.s
  have hy : 0 < y := by unfold y; positivity
  have hk : F.k ≤ y := le_add_of_nonneg_right F.sp.le
  have hf : 2*F.w ≤ F.f+F.h := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (F.f-F.h),F.wf']
  have hb := overcharge hy (le_add_of_nonneg_left F.kp.le) F.wf.le F.wp F.kp
    (show 0 ≤ 1+F.a*F.η by positivity) F.wf'.le hf F.hf.le hk
  have ht := product_less F.kp hk F.vt (F.ua.trans F.av) F.sum F.center
  simp only [Frame.square,Frame.ceiling,allotted,Frame.pair,mul_one,← F.center] at hc
  have he := account F.jp (a := F.a) (η := F.η) hy F.kp F.sp F.hp F.wp F.fp F.AP F.bp
    F.loss_one (le_max_right _ _) F.wf.le hb
    (hc.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (sq_nonneg _)) (by positivity)) le_rfl))
  have hq : (y+(F.s+F.J)/2)/(y+F.w) = F.P₁+(1-F.P₁)*((F.η*F.w+F.z)/2) := by
    change (y+(F.s+F.J)/2)/(y+F.w) = y/(y+F.w)+(1-y/(y+F.w))*((F.η*F.w+F.z)/2)
    unfold Scale.J
    field_simp
    linarith only [F.sw]
  have he' : y/(y+F.s) = 1-F.P₂ := by
    change _ = 1-F.s/(y+F.s)
    field_simp
    ring
  rw [he',hq] at he
  exact he

end
end SPR.N9.Roof

