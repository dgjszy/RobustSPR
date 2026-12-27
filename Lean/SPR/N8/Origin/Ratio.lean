import SPR.N8.Origin.Width

/-!
# The two late evaluations of the common odd product

Multiply the ratios supplied by the two differently factored spectra.
Each affine remainder contributes at most k/j. The paired contacts
cancel, leaving a strict comparison of the monic quadratic at j and k.
-/

namespace SPR.N8.Origin

open Polynomial Chord

noncomputable section

private theorem cancel {s A B C t u v w : ℝ} (ht : 0 < t) (ha : 0 < A) (hb : 0 < B)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hu' : u ≤ t) (hv' : v ≤ t)
    (h₀ : t ^ 2 * A * B < s) (h₁ : s = u * C ^ 2 * A ^ 2) (h₂ : s = v * w * B ^ 2) :
    t ^ 2 < C ^ 2 * w := by
  by_contra! h
  have hh := pow_lt_pow_left₀ h₀ (by positivity) (by decide : 2 ≠ 0)
  have h₃ : u * v ≤ t ^ 2 := by rw [sq]; exact mul_le_mul hu' hv' hv ht.le
  have h₄ : s ^ 2 ≤ (t ^ 2 * A * B) ^ 2 := calc
    s ^ 2 = (u * v) * (C ^ 2 * w) * (A * B) ^ 2 := by
      rw [sq]
      conv_lhs => lhs; rw [h₁]
      conv_lhs => rhs; rw [h₂]
      ring
    _ ≤ t ^ 2 * t ^ 2 * (A * B) ^ 2 := by gcongr
    _ = _ := by ring
  exact hh.not_ge h₄

variable {x i b c j f g k h m v l d u : ℝ}

/-- The two common readings before estimating the roots of the odd cubics. -/
def floor (j k b c f g : ℝ) :=
  (k / j) ^ 2 * (dist j k b * dist j k c) * (dist j k f * dist j k g)

private theorem affine_ratio (hj : 0 < j) (hjk : j < k) (hl : 0 < l) (hd : 0 ≤ d) :
    (l * k + d) / (l * j + d) ≤ k / j := by
  rw [div_le_div_iff₀ (by positivity) hj]
  linarith only [mul_nonneg hd (sub_nonneg.mpr hjk.le)]

/-- A lower bound on the actual product ratio supplies the last price. -/
theorem late_ratio {S X : ℝ[X]} (a : Order x i b c j f g k h)
    (hl : 0 < l) (hd : 0 ≤ d) (hu : u ≤ 0) (hq : ∀ t, 0 < t → 0 ≤ quad m v t)
    (hS : ∀ t, S.eval t = (l * t + d) * (h - t) ^ 2 * ((t - b) * (t - c)) ^ 2)
    (hX : ∀ t, X.eval t = (t - u) * quad m v t * ((t - f) * (t - g)) ^ 2)
    (hj : S.eval j = X.eval j) (hk : S.eval k = X.eval k)
    (hr : floor j k b c f g < ratio j k S) :
    quad m v j * ((h - j) * k) ^ 2 < quad m v k * ((h - k) * j) ^ 2 := by
  have hjp := a.jp
  have hkp := a.kp
  have hju := sub_pos.mpr (hu.trans_lt hjp)
  have hku := sub_pos.mpr (hu.trans_lt hkp)
  have hbj := a.bc.trans a.cj
  have hfk := a.fg.trans a.gk
  have hp₁ := mul_pos (dist_pos hbj.ne (hbj.trans a.jk).ne) (dist_pos a.cj.ne a.ck.ne)
  have hp₂ := mul_pos (dist_pos a.jf.ne' hfk.ne) (dist_pos (a.jf.trans a.fg).ne' a.gk.ne)
  have hp₃ := div_pos hkp hjp
  have hs : ratio j k S = (l * k + d) / (l * j + d) * dist j k h ^ 2 *
      (dist j k b * dist j k c) ^ 2 := by
    rw [ratio,hS,hS]
    simp only [abs_mul,abs_pow,abs_sub_comm h,abs_of_pos (show 0 < l * k + d by positivity),
      abs_of_pos (show 0 < l * j + d by positivity),mul_div_mul_comm,← div_pow,Chord.dist]
  have hx : ratio j k S = (k - u) / (j - u) * (quad m v k / quad m v j) *
      (dist j k f * dist j k g) ^ 2 := by
    rw [ratio,hk,hj,hX,hX]
    simp only [abs_mul,abs_pow,abs_of_pos hku,abs_of_pos hju,abs_of_nonneg (hq _ hkp),
      abs_of_nonneg (hq _ hjp),mul_div_mul_comm,← div_pow,Chord.dist]
  have hqj : 0 < quad m v j := by
    apply lt_of_le_of_ne (hq _ hjp)
    intro he
    have hp : 0 < ratio j k S := (mul_pos (mul_pos (sq_pos_of_pos hp₃) hp₁) hp₂).trans hr
    simp [hx,← he] at hp
  have hu' : (k - u) / (j - u) ≤ k / j := by
    rw [div_le_div_iff₀ hju hjp]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr a.jk).le hu]
  have h₁ := cancel hp₃ hp₁ hp₂ (div_pos hku hju).le
    (div_nonneg (hq _ hkp) hqj.le) (affine_ratio hjp a.jk hl hd) hu' hr hs hx
  have h₂ := sub_pos.mpr (a.jk.trans a.kh)
  rw [Chord.dist,abs_sub_comm k,abs_sub_comm j,abs_of_pos (sub_pos.mpr a.kh),abs_of_pos h₂,
    div_pow,div_pow,← mul_div_mul_comm,div_lt_div_iff₀ (sq_pos_of_pos hjp)
      (mul_pos (sq_pos_of_pos h₂) hqj)] at h₁
  linarith only [h₁]

end
end SPR.N8.Origin
