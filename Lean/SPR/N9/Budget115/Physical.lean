import SPR.N9.Budget115.Total
import SPR.N9.Initial115.Physical

/-!
# The eleven spacings and the even correction in the same physical chart
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

theorem correction_paid (L : Twin.Pair) : 0 < (M.moved L).correction (M.moved L).x := by
  let D := M.moved L
  apply div_pos _ D.high_mid
  have e := M.even_pos (D.αp.trans (D.ατ.trans D.τx)).le
  rw [M.split_even L] at e
  have ep : D.p = M.factor * D.g := M.scale_odds.symm
  change 0 < D.g * D.high D.x - D.p * D.low D.x
  rw [ep]
  linarith only [mul_pos D.gp e]

theorem tail_ratio {R : ℝ[X]} (h : M.Tail R) {L : Twin.Pair}
    (he : ∀ t, R.eval (t + M.pivot) = M.fee true * L.val t) :
    L.val (M.z-M.ω)/(M.p-M.ω-(M.z-M.ω))/(M.q-M.ω-(M.z-M.ω)) <
      L.val (M.x-M.ω)/(M.p-M.ω-(M.x-M.ω))/(M.q-M.ω-(M.x-M.ω)) := by
  have form (t : ℝ) (ht : t < M.seven.t) :
      M.fee true*(L.val (t-M.zero-M.ω)/(M.p-M.ω-(t-M.zero-M.ω))/
        (M.q-M.ω-(t-M.zero-M.ω))) = h.kernel.value t := by
    rw [← mul_div_assoc,← mul_div_assoc,← he,
      show t-M.zero-M.ω+M.pivot=t by unfold pivot; ring,← h.normalized ht]
    unfold p q
    simp only [sub_sub_sub_cancel_right]
    have ht₁ := sub_pos.mpr ht
    have ht₂ := sub_pos.mpr (ht.trans M.order_pq)
    field_simp
  have hs : M.D.w 4 < M.five.t := M.five.left _ (by decide) (by decide)
  have hz : M.first.t < M.five.t := (M.first.right 4 (by decide) (by decide)).trans hs
  have hx : M.five.t < M.seven.t :=
    (M.five.right 7 (by decide) (by decide)).trans (M.seven.left 7 (by decide) (by decide))
  apply (mul_lt_mul_iff_right₀ (M.fee_pos true)).mp
  unfold z x
  rw [form _ (hz.trans hx),form _ hx,← sub_pos, h.kernel.chord hz hx]
  exact mul_pos (sub_pos.mpr hz) (h.kernel.rise hz hs.le hx)

theorem total_price (L : Twin.Pair) :
    (M.moved L).total (M.p-M.ω) < 1/(M.q-M.x) := by
  obtain ⟨R,h⟩ := M.obtain_tail
  obtain ⟨P,hv,he⟩ := h.compare
  have r := hv.sum_lt (sub_lt_sub_right M.ny M.ω) (sub_lt_sub_right M.jp M.ω)
    (sub_lt_sub_right M.pq M.ω) (M.correction_paid P) (M.tail_ratio h he)
  rw [show M.q-M.x = M.q-M.ω-(M.x-M.ω) by ring]
  exact r

end
end SPR.N9.FreePin.Layout
