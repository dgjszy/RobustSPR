import SPR.N9.PairedCarrier.Reading
import SPR.N9.PairedCarrier.Cancel
import SPR.N9.PairedCarrier.Discount
import SPR.N9.PairedCarrier.Reverse
import SPR.N9.TerminalDrop.Physical

/-!
# Two powers suffice for a joint test of the first and sixth pins

Lower estimates for the two late locations enter the height term.
One upper estimate controls the weight and the first reading. No
true endpoint roots, widths or auxiliary quartics occur in the prices.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open PairedCarrier FourValues Polynomial Terminal.Frame

variable (M : Layout)

def highShare (P Q T : ℝ) :=
  (1 - weight T (M.D.w 6) M.five.t M.first.t) * (M.atH / M.lossAt M.five.t *
    CarrierGap.ratio (M.D.w 4) M.fourH.t P Q M.five.t (M.D.w 6))

def firstShare (T : ℝ) :=
  weight T (M.D.w 6) M.five.t M.first.t * (M.lossAt M.first.t / M.lossAt M.five.t *
    CarrierGap.ratio (M.D.w 4) M.fourH.t T T M.five.t M.first.t)

def sharedPrice (P Q T : ℝ) :=
  PairedCarrier.cost (M.highShare P Q T) (M.highShare P Q T / M.lateMultiplier P) (M.firstShare T)
    (M.D.w 6) P M.first.t M.five.t

theorem paired_values {P Q T : ℝ} (hp : M.D.w 7 ≤ P) (hq : M.D.w 7 ≤ Q)
    (hp' : P ≤ M.seven.t) (hq' : Q ≤ M.sevenH.t) (ht : M.sevenH.t ≤ T) :
    let W := M.D.W false
    W.eval M.five.t < M.highShare P Q T * W.eval (M.D.w 6) +
      M.highShare P Q T / M.lateMultiplier P * W.eval P + M.firstShare T * W.eval M.first.t := by
  obtain ⟨J,K,H⟩ := M.crossing
  have hz := M.first.right 4 (by decide) (by decide)
  have hs := M.four.left 4 (by decide) (by decide)
  have hx := M.five.right 6 (by decide) (by decide)
  have hj := M.ok.mono 6 7 (by decide) (by decide) (by decide)
  have he := M.seven.left 7 (by decide) (by decide)
  have hu := (hz.trans hs).trans (M.order_uv.trans M.order_vx)
  have ht' := M.order_pq.le.trans ht
  have ht₁ := hj.trans he
  have ht₂ := hx.trans ht₁
  have h₁ := CarrierGap.compare hs.le M.order_uv M.order_vx hx
    (hj.trans_le hp) (hj.trans_le hq) hp' hq'
  have h₂ := PairedCarrier.reverse hz hs.le M.order_uv M.order_vx ht₂ M.order_pq ht
  rw [CarrierGap.ratio_eq M.four.t] at h₁ h₂
  have h₃ := H.joint_height ht'
  dsimp only at h₃
  rw [H.physical _ M.order_vx, M.lower_x, H.physical _ (M.order_vx.trans hx),
    H.read_first] at h₃
  have h₄ := PairedCarrier.bounds hu hx (ht₁.trans_le ht')
  exact PairedCarrier.cancel M.lossAt_pos M.atH_pos M.loss_first
    (mul_pos (CarrierGap.before M.order_uv M.order_vx) (PinCone.regular M.order_pq ht₂))
    (mul_pos (CarrierGap.before M.order_uv (M.order_vx.trans hx)) (PinCone.regular M.order_pq ht₁))
    (mul_pos (PinCone.regular M.order_uv (hz.trans hs))
      (PinCone.regular M.order_pq (hu.trans ht₂))) (M.late_pos hp) M.lop
    (M.ok.pos false _ M.hh_mem.1) (M.ok.pos false _ ((M.hh_mem.1.trans hj).trans_le hp))
    (M.ok.pos false _ M.first.pos) h₄.1 h₄.2 h₁ h₂ (M.raw_height hp hp') h₃

theorem paired_powers {rev : Bool} (hm : MonicChart M.D rev) {P Q T : ℝ}
    (hp : M.D.w 7 ≤ P) (hq : M.D.w 7 ≤ Q) (hp' : P ≤ M.seven.t)
    (hq' : Q ≤ M.sevenH.t) (ht : M.sevenH.t ≤ T) :
    1 < M.sharedPrice P Q T (if rev then 1 else 0) ∨ 1 < M.sharedPrice P Q T 4 := by
  have hz := (M.first.right 3 (by decide) (by decide)).trans
    (M.five.left 3 (by decide) (by decide))
  have hx := M.five.right 6 (by decide) (by decide)
  have ht' := M.hh_mem.2.trans_le (M.order_pq.le.trans ht)
  have h₁ := PairedCarrier.bounds hz hx ht'
  have ha : 0 ≤ M.highShare P Q T := by
    unfold highShare CarrierGap.ratio
    exact mul_nonneg (sub_nonneg.mpr h₁.2.le) (mul_nonneg
      (div_pos M.atH_pos M.lossAt_pos).le (by positivity))
  have hb : 0 ≤ M.firstShare T := by
    unfold firstShare CarrierGap.ratio
    exact mul_nonneg h₁.1.le (mul_nonneg
      (div_pos M.loss_first M.lossAt_pos).le (by positivity))
  have hr : rev = true → (M.D.W false).coeff 0 = 0 := by
    rintro rfl
    exact hm.missing
  exact PairedCarrier.endpoints M.width_positive hr ha (div_nonneg ha (M.late_pos hp).le) hb
    M.hh_mem.1.le ((M.ok.wpos 7 (by decide) (by decide)).le.trans hp) M.first.pos.le
    M.five.pos (M.paired_values hp hq hp' hq' ht)

/-- The upper terminal estimate can be specified using just the two
earlier locations and the last weak cubic root. -/
theorem paired_projection {rev : Bool} (hm : MonicChart M.D rev) {P Q B : ℝ}
    (hp : M.D.w 7 ≤ P) (hq : M.D.w 7 ≤ Q) (hp' : P ≤ M.seven.t)
    (hq' : Q ≤ M.sevenH.t) (hb : 0 ≤ B)
    (he : (M.D.w 7 - M.first.t) * (M.D.w 7 - M.five.t) ≤ B ^ 2) :
    1 < M.sharedPrice P Q (M.D.w 7 + B) (if rev then 1 else 0) ∨
      1 < M.sharedPrice P Q (M.D.w 7 + B) 4 := by
  have hy := M.narrow_tail
  simp only [q, j, z, x, sub_sub_sub_cancel_right] at hy
  have hu := le_of_sq_le_sq (hy.trans_le he).le hb
  apply M.paired_powers hm hp hq hp' hq'
  linarith only [hu]

end
end SPR.N9.FreePin.Layout
