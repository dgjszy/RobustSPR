import SPR.N9.Variance.Change
import SPR.N9.Variance.Left
import SPR.N9.Variance.Right
import SPR.N9.Variance.Positive

/-!
# The four-position inequality with retained high-root factors

`price_bound` proves the real-centre inequality (1339) of the nonic
projection. The last node and the interpolation parameter range over the
full permitted intervals. The proof uses partial fractions and squares.
-/

namespace SPR.N9.Variance

theorem Data.valid (S : Data) : S.chart.Valid where
  jp := S.Jp
  ap := S.JA.le
  mp := S.mp.le
  kp := S.kp.le
  dp := S.dp.le
  bp := S.Bp
  yp := S.yp
  yl := S.yl
  lp := S.Lp
  cp := S.cp.le
  cl := S.cl
  cross := S.cross
  left := S.left
  right := S.right

/-- The terminal node and the outer scale are both one. -/
theorem Data.unit (S : Data) (T : ℝ) :
    S.p + (1 - S.z * S.x) / 2 < price S.a S.b S.x S.u 1 1 S.p S.z T := by
  let t := (T - S.b) / (S.u - S.b)
  have he : S.centre t = T := by
    unfold centre t
    rw [mul_div_cancel₀ _ (sub_pos.mpr S.bu).ne']
    ring
  have hv := S.valid.bound t
  rw [← S.shifted_price, he] at hv
  change (1 - S.z * S.x) / 2 < _ at hv
  linarith only [hv]

theorem Data.terminal (S : Data) {v : ℝ} (huv : S.u < v) (hv : v ≤ 1) (T : ℝ) :
    S.p + (1 - S.z * S.x) / 2 < price S.a S.b S.x S.u v 1 S.p S.z T := by
  have h₁ := S.unit T
  have h₂ : 0 < 1 - S.z * S.b / 1 := by
    rw [div_one]
    exact sub_pos.mpr ((mul_le_of_le_one_left S.bp.le S.zl).trans_lt S.bl)
  have h₃ : 0 < 1 - S.z * S.u / 1 := by
    rw [div_one]
    exact sub_pos.mpr ((mul_le_of_le_one_left S.up.le S.zl).trans_lt S.ul)
  have hB := mul_pos
    (div_pos (mul_pos S.bp (sub_pos.mpr S.bl)) (sub_pos.mpr S.bx)) h₂
  have hU := mul_pos
    (div_pos (mul_pos S.up (sub_pos.mpr S.ul)) (sub_pos.mpr S.bu)) h₃
  have h := move_last S.ab S.bx S.xu huv hv hB.le hU.le S.p_pos.le
    (S.p * (S.b - S.a) * S.a / (S.a - S.p * S.x / 1 * S.b)) T
  have hp : 0 < price S.a S.b S.x S.u 1 1 S.p S.z T - S.p := by
    have hl : 0 < 1 - S.z * S.x := S.Lp
    linarith only [hl,h₁]
  have h₄ := mul_le_mul_of_nonneg_right (sub_le_sub_right hv S.a) hp.le
  have hh : price S.a S.b S.x S.u 1 1 S.p S.z T ≤ price S.a S.b S.x S.u v 1 S.p S.z T := by
    have hh' : price S.a S.b S.x S.u 1 1 S.p S.z T - S.p ≤
        price S.a S.b S.x S.u v 1 S.p S.z T - S.p :=
      (mul_le_mul_iff_right₀ (sub_pos.mpr (S.au.trans huv))).mp (h₄.trans h)
    linarith only [hh']
  exact h₁.trans_le hh

variable {a b x u v i p z : ℝ}

/-- Interpolation is in the actual price, with the same centre at both ends. -/
theorem price_unit (hb : 0 < b) (hbx : b < x) (hxu : x < u) (huv : u < v)
    (hv : v ≤ 1) (hp : 1 ≤ p) (hpa : p * x * b < a) (hab : a < b)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (T : ℝ) :
    p + (1 - z * x) / 2 < price a b x u v 1 p z T := by
  have h (w : ℝ) (hw : w = 0 ∨ w = 1) :
      p + (1 - w * x) / 2 < price a b x u v 1 p w T := by
    let S : Data := ⟨a,b,x,u,p,w,hb,hbx,hxu,huv.trans_le hv,hp,hpa,hab,hw⟩
    exact S.terminal huv hv T
  have h₀ := h 0 (Or.inl rfl)
  have h₁ := h 1 (Or.inr rfl)
  rcases eq_or_lt_of_le hz with he | hpos
  · rwa [← he]
  have h₂ := mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.mpr hz')
  have h₃ := mul_lt_mul_of_pos_left h₁ hpos
  have he : price a b x u v 1 p z T =
      (1 - z) * price a b x u v 1 p 0 T + z * price a b x u v 1 p 1 T := by
    unfold price four
    ring
  rw [he]
  linarith only [h₂,h₃]

private theorem scaled_four (hi : 0 < i) (a b u v A B U V T : ℝ) :
    four (a/i) (b/i) (u/i) (v/i) (A/i) (B/i) (U/i) (V/i) (T/i) =
      four a b u v A B U V T := by
  unfold four
  simp only [← sub_div]
  field_simp

theorem price_scale (hi : 0 < i) (a b x u v p z T : ℝ) :
    price (a/i) (b/i) (x/i) (u/i) (v/i) 1 p z (T/i) =
      price a b x u v i p z T := by
  have h₁ : p * (b/i - a/i) * (a/i) / (a/i - p * (x/i) / 1 * (b/i)) =
      p * (b-a) * a / (a - p*x/i*b) / i := by
    rw [← sub_div,div_one, ← mul_div_assoc p x, ← mul_div_assoc _ b, ← sub_div]
    field_simp
  have sub_one (t : ℝ) : 1 - t / i = (i - t) / i := by rw [sub_div, div_self hi.ne']
  have h₂ : b/i * (1-b/i) / (x/i-b/i) * (1-z*(b/i)/1) =
      b*(i-b)/(x-b)*(1-z*b/i)/i := by
    rw [← sub_div, sub_one]
    field_simp
  have h₃ : u/i * (1-u/i) / (u/i-b/i) * (1-z*(u/i)/1) =
      u*(i-u)/(u-b)*(1-z*u/i)/i := by
    rw [← sub_div, sub_one]
    field_simp
  unfold price
  rw [h₁,h₂,h₃,← sub_div,← mul_div_assoc,scaled_four hi]

/-- Nonic four-node variance bound with any real centre and outer scale.
The gain can equal one, and the final node can coincide with the scale. -/
theorem price_bound (hb : 0 < b) (hbx : b < x) (hxu : x < u) (huv : u < v)
    (hvi : v ≤ i) (hp : 1 ≤ p) (hpa : p * x / i * b < a) (hab : a < b)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (T : ℝ) :
    p + (1 - z * x / i) / 2 < price a b x u v i p z T := by
  have hi := (((hb.trans hbx).trans hxu).trans huv).trans_le hvi
  have h₁ : p * (x/i) * (b/i) < a/i := by
    rw [← mul_div_assoc p, ← mul_div_assoc _ b]
    exact div_lt_div_of_pos_right hpa hi
  have h := price_unit (div_pos hb hi) (div_lt_div_of_pos_right hbx hi)
    (div_lt_div_of_pos_right hxu hi) (div_lt_div_of_pos_right huv hi)
    ((div_le_one hi).2 hvi) hp h₁ (div_lt_div_of_pos_right hab hi) hz hz' (T/i)
  rwa [price_scale hi, ← mul_div_assoc z] at h

end SPR.N9.Variance

