import SPR.N9.Split.Shifted

/-!
# A square majorant for the price in the reflected scale

The linear and quadratic width bounds couple the sum of the high
reciprocals to the price at zero. The AM–GM estimate below uses
both reciprocals, with the smaller pole subtracted from just one.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Split

variable {S : Scale}

theorem square_pair {a b k x : ℝ} (hk : 0 ≤ k) (ha : k < a)
    (hb : b * x < 1) (hd : k * x < 1) :
    4 * ((1 - a*x) * (1 - b*x)) ≤ (2 - (a + b - k)*x)^2 * (1 - k*x) := by
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg hk (sub_pos.mpr ha).le) (sq_nonneg x))
    (sub_pos.mpr hb).le
  have h₂ := mul_nonneg (sq_nonneg ((a-k)*x - b*x)) (sub_pos.mpr hd).le
  linarith only [h₁,h₂]

theorem square_flip (S : Scale) {t : ℝ} (hp : 0 < t) (ht : t < 1) :
    4 * S.flip.price t * (1 - t) ≤
      S.p * (2 - (S.H.r + S.H.s - S.H.a) * t)^2 := by
  have hb := (mul_lt_of_lt_one_right S.H.sp ht).trans S.H.lt
  have hd := (mul_lt_mul_of_pos_right (S.H.ar.trans S.H.rs) hp).trans hb
  have he := square_pair S.H.nonneg S.H.ar hb hd
  change 4 * (S.p * (1 - S.H.r*t) * (1 - S.H.s*t) / ((1-S.H.a*t)*(1-t))) * (1-t) ≤ _
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀
    (mul_pos (sub_pos.mpr hd) (sub_pos.mpr ht))]
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos S.gain (sub_pos.mpr ht)).le]

theorem small_sum (hs : S.Positive) (h₀ : S.L.a = 0) : S.L.r + S.L.s < 1 := by
  have h := hs.first.1
  rw [Side.gap,h₀] at h
  linarith only [h]

theorem small_price (hs : S.Positive) (h₀ : S.L.a = 0) :
    S.p * S.L.s < 1 - S.L.r := by
  have h := hs.price
  rw [h₀] at h
  linarith only [h,mul_lt_mul_of_pos_right hs.p1 S.L.rp]

theorem remote_sum (hs : S.Positive) (h₀ : S.L.a = 0) :
    (2 - (S.H.r + S.H.s - S.H.a) * (S.x * S.L.s))^2 <
      (3 - S.L.s - S.x * S.L.s - S.L.r)^2 := by
  have h := hs.Tlt
  rw [S.ratio,Side.gap] at h
  have hp := (mul_lt_of_lt_one_right S.pos S.L.lt).trans S.lt
  have ht := mul_pos S.pos S.L.sp
  have hm : 0 < 2 - (S.H.r + S.H.s - S.H.a) * (S.x * S.L.s) := by
    linarith only [mul_lt_mul_of_pos_right (S.H.rs.trans S.H.lt) ht,
      mul_lt_mul_of_pos_right S.H.lt ht,mul_nonneg S.H.nonneg ht.le,hp]
  apply pow_lt_pow_left₀ _ hm.le (by decide)
  linarith only [mul_lt_mul_of_pos_right h S.L.sp,small_price hs h₀]

/-- Only the first low root is required to vanish. -/
theorem square_at_pole (hs : S.Positive) (h₀ : S.L.a = 0) :
    4 * S.flip.price (S.x * S.L.s) * (1 - S.x * S.L.s) <
      S.p * (3 - S.L.s - S.x * S.L.s - S.L.r)^2 :=
  (square_flip S (mul_pos S.pos S.L.sp)
    ((mul_lt_of_lt_one_right S.pos S.L.lt).trans S.lt)).trans_lt
    (mul_lt_mul_of_pos_left (remote_sum hs h₀) S.gain)

end SPR.N9.FifthGain
end
