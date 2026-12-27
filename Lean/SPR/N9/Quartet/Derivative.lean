import Mathlib.Tactic

/-!
# How a secant and the far derivative transport the relative gain
-/

namespace SPR.N9.Quartet

noncomputable section


theorem factor_cover {m p k N R χ : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hc : 0 < 1 + k / m)
    (hr : 0 < R) (h₁ : R < χ) (h₂ : χ < m / p)
    (hn : 0 ≤ N) (hk : k / p ≤ N) :
    (1 + k / m) * R ^ 2 ≤ N * χ + χ ^ 2 := by
  have hχ := hr.trans h₁
  have he : (1 + k / m) * χ ≤ N + χ := by
    rcases le_or_gt k 0 with hl|hl
    · linarith only [hn,mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hl hm.le) hχ.le]
    have hf := mul_lt_mul_of_pos_left h₂ (div_pos hl hm)
    have hx : k / m * (m / p) = k / p := by field_simp
    linarith only [hf,hx,hk]
  linarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h₁ hr.le (by decide : 2 ≠ 0)) hc,
    mul_le_mul_of_nonneg_right he hχ.le]

theorem compensated {R χ N a b A B c : ℝ} (hn : 0 ≤ N)
    (ha : 0 ≤ a) (hd : χ * a ≤ B - A) (hb : χ ^ 2 * a ≤ b)
    (hc : c * R ^ 2 ≤ N * χ + χ ^ 2) :
    A * N + c * R ^ 2 * a ≤ B * N + b := by
  linarith only [mul_le_mul_of_nonneg_left hd hn,hb,mul_le_mul_of_nonneg_right hc ha]

theorem carry_derivative {R U V A B a b c d n t J x y H W N : ℝ}
    (hu : 0 < U) (hv : (1 + t) * U < V) (hA : 0 < A)
    (hc : 0 < c) (ht : 0 < t) (hn : 0 ≤ N) (ha : 0 ≤ a)
    (hd : A * N + c * R ^ 2 * a ≤ B * N + b)
    (h₀ : V * (B * (1 + J)) * (y - n) ≤ U * (A * R ^ 2) * (c * x - d))
    (h₁ : A * R ^ 2 * x < A * (R ^ 2 * H + 2 * R * W) + a * R ^ 2)
    (h₂ : B * N + b < B * (1 + J) * (y - n)) :
    (1 + t) * N < c * R ^ 2 * H - d * R ^ 2 + 2 * c * R * W := by
  have hpos := mul_pos (add_pos zero_lt_one ht) hu
  have hpaid := mul_nonneg (mul_nonneg hc.le (sq_nonneg R)) ha
  have he : 0 < B * (1 + J) * (y - n) := by
    linarith only [hd,h₂,hpaid,mul_nonneg hA.le hn]
  have h₃ := mul_lt_mul_of_pos_right hv he
  have h₄ : (1 + t) * (A * N + c * R ^ 2 * a) < A * R ^ 2 * (c * x - d) := by
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [h₀,h₃,mul_lt_mul_of_pos_left (hd.trans_lt h₂) hpos]
  apply lt_of_mul_lt_mul_left _ hA.le
  linarith only [h₄,mul_lt_mul_of_pos_left h₁ hc,mul_nonneg ht.le hpaid]

end
end SPR.N9.Quartet

