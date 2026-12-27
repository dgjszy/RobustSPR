import SPR.N8.Terminal445.Window

/-!
# The cubic pole comparison for every parameter beyond the weak root
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

theorem identity {r : ℝ} (hr : 0 ≤ r) :
    low P.G (T.sample r) * (1 + r) ^ 3 =
    low P.G (1 / T.v) * ((r + T.σ) * (T.a - r) * (T.b - r)) := by
  calc
    _ = ((1 - P.G.K * T.sample r) * (1 + r)) *
      ((1 - P.G.N * T.sample r) * (1 + r)) *
      ((1 + T.sample r / P.G.i) * (1 + r)) := by
        unfold low
        rw [pow_succ, sq]
        ac_rfl
    _ = _ := by
      rw [T.line T.vK hr, T.line T.vN hr, T.front hr]
      simp only [neg_mul, mul_neg, neg_neg]
      unfold low a b
      ac_rfl

theorem test {r : ℝ} (hr : T.D ≤ r) (hb : r ≤ T.b) :
    low P.G (T.sample r) < low P.G (1 / T.v) := by
  have hp := T.Dp.le.trans hr
  apply T.window
  · rw [D, pole, div_le_iff₀ (sub_pos.mpr T.vd)] at hr
    rw [sample, div_le_div_iff₀ P.G.dp (mul_pos T.vp (by positivity))]
    linarith only [hr]
  · rw [b, pole, le_div_iff₀ (sub_pos.mpr T.vK)] at hb
    rw [sample, div_le_div_iff₀ (mul_pos T.vp (by positivity)) P.G.Kp]
    linarith only [hb]

private theorem beyond {a b s r : ℝ} (hb : 0 < b) (h : b < a)
    (hs : 0 < s) (hs₁ : s < 1) (hr : b ≤ r) :
    (r + s) * (a - r) * (b - r) < (1 + r) ^ 3 := by
  have hp := hb.trans_le hr
  rcases le_total r a with ht | ht
  · refine lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (add_pos hp hs).le (sub_nonneg.mpr ht))
        (sub_nonpos.mpr hr)) (by positivity)
  rw [show (r + s) * (a - r) * (b - r) = (r + s) * (r - a) * (r - b) by ring,
    pow_succ, sq]
  have hv := sub_nonneg.mpr ht
  have hu := sub_nonneg.mpr hr
  have ha := hb.trans h
  have he : (r + s) * (r - a) ≤ (1 + r) * (1 + r) :=
    mul_le_mul (by linarith only [hs₁]) (by linarith only [ha]) hv (by positivity)
  exact (mul_le_mul_of_nonneg_right he hu).trans_lt (mul_lt_mul_of_pos_left
    (by linarith only [hb]) (by positivity))

/-- Positive sign of the upper odd end extends to the second lower odd root. -/
theorem cubic {r : ℝ} (hr : T.D ≤ r) :
    (r + T.σ) * (T.a - r) * (T.b - r) < (1 + r) ^ 3 := by
  rcases le_total r T.b with h | h
  · have hp := T.Dp.trans_le hr
    apply lt_of_mul_lt_mul_left _ T.tail_sign.le
    rw [← T.identity hp.le]
    exact mul_lt_mul_of_pos_right (T.test hr h) (by positivity)
  exact beyond T.bp (T.bA.trans T.Aa) T.σp T.σ1 h

end Trace

end
end SPR.N8.Terminal445
