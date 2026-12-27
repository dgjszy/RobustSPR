import SPR.N8.Horizontal.Cross
import SPR.N8.Horizontal.Discount

/-!
# An interior test using no fourth-order expansion
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

def P₀ := F.k/(F.k+F.w)
def P₁ := (F.k+F.s)/(F.k+F.s+F.w)
def P₂ := F.s/(F.k+F.s+F.s)
def P₃ := F.k/(F.k+F.s)

/-- The resulting scalar lower bound keeps both factors involving P₂. -/
theorem inside (hc : F.square (F.k + F.s) 1 ≤
    F.ceiling (F.k + F.s) 1 + F.bill (F.k + F.s) 1) :
    ((1 - F.P₂) * (1 - F.loss * F.P₂)) ^ 2 ≤
      (F.P₁ * (1 - F.P₂) * (1 - F.a * F.P₃) * (1 - F.η * F.P₃)) ^ 2+
        2 * F.P₁ * (F.P₁ + (1 - F.P₁) * F.z) * (2 + F.P₀ * (1 + F.a * F.η)) := by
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
  have hb := overcost hy F.wf.le F.wp F.kp (show 0 ≤ 1+F.a*F.η by positivity)
    F.wf'.le hf F.hf.le hk
  have ht := product_less F.kp hk F.vt (F.ua.trans F.av) F.sum F.center
  simp only [Frame.square,Frame.ceiling,Frame.bill,Frame.pair,mul_one,← F.center] at hc
  have he := weight (a := F.a) (η := F.η) hy F.kp F.sp F.hp F.wp F.fp F.AP F.bp
    F.loss_one (le_max_right _ _) F.wf.le hb
    (hc.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (sq_nonneg _)) le_rfl))
  have hq : (y+F.s)/(y+F.w) = F.P₁+(1-F.P₁)*F.z := by
    change (y+F.s)/(y+F.w) = y/(y+F.w)+(1-y/(y+F.w))*F.z
    field_simp
    linarith only [F.sw]
  have he' : y/(y+F.s) = 1-F.P₂ := by
    change _ = 1-F.s/(y+F.s)
    field_simp
    ring
  rw [he',hq] at he
  exact he

end Scale

end
end SPR.N8.Horizontal
