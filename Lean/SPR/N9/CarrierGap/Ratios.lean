import SPR.N9.PinCone.Pairs

/-!
# Comparing the four factors in the carrier
-/
namespace SPR.N9.CarrierGap
noncomputable section
open PinCone
variable {s u v x h p q P Q : ℝ}

def ratio (u v p q x h : ℝ) :=
  ((x - u) / (h - u)) ^ 2 * ((x - v) / (h - v)) ^ 2 *
    (((p - x) / (p - h)) ^ 2 * ((q - x) / (q - h)) ^ 2)

theorem compare (hs : s ≤ u) (hu : u < v) (hv : v < x) (hx : x < h)
    (hp : h < P) (hq : h < Q) (hP : P ≤ p) (hQ : Q ≤ q) :
    ratio u v p q x h ≤ ratio s v P Q x h := by
  have hu' := hu.trans hv
  have h₁ : (x - u) / (h - u) ≤ (x - s) / (h - s) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hu'.trans hx)) (sub_pos.mpr (hs.trans_lt (hu'.trans hx)))]
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hx.le)]
  have h₂ {a b : ℝ} (ha : h < a) (hb : a ≤ b) :
      (b - x) / (b - h) ≤ (a - x) / (a - h) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (ha.trans_le hb)) (sub_pos.mpr ha)]
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hx.le)]
  have hn {b : ℝ} (hb : h < b) : 0 ≤ (b - x) / (b - h) :=
    (div_pos (sub_pos.mpr (hx.trans hb)) (sub_pos.mpr hb)).le
  have ha := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hu'.le)
    (sub_nonneg.mpr (hu'.trans hx).le)) h₁ 2
  unfold ratio
  exact mul_le_mul (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    (mul_le_mul (pow_le_pow_left₀ (hn (hp.trans_le hP)) (h₂ hp hP) 2)
      (pow_le_pow_left₀ (hn (hq.trans_le hQ)) (h₂ hq hQ) 2)
      (sq_nonneg _) (sq_nonneg _)) (by positivity) (by positivity)

theorem ratio_eq (u v p q x h : ℝ) :
    ratio u v p q x h = (square u v x * square p q x) / (square u v h * square p q h) := by
  unfold ratio square
  rw [← neg_sub x p, ← neg_sub x q, ← neg_sub h p, ← neg_sub h q]
  simp only [div_pow, mul_pow, neg_sq]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm]

theorem before (hu : u < v) (hv : v < x) :
    0 < square u v x := pow_pos (mul_pos (sub_pos.mpr (hu.trans hv)) (sub_pos.mpr hv)) _

end
end SPR.N9.CarrierGap
