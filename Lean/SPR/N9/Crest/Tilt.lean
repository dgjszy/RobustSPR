import Mathlib.Tactic

/-!
# Two-point replacement without a second descending function
-/
namespace SPR.N9.Crest
noncomputable section

def fee (a k μ x : ℝ) := (1 - μ * x) / (1 - k * μ * x) * (1 - a / x)
def peak (s m x : ℝ) := (1 - m ^ 2 * x) / (1 - m * s * x) ^ 2

variable {a k μ b h s m : ℝ}

theorem unit_mul {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : y ≤ 1) :
    0 < 1 - y * x := sub_pos.mpr ((mul_le_of_le_one_left hx.le hy).trans_lt hx')

theorem fee_pos (hk : 0 < k) (hk' : k < 1) (hμ : μ ≤ 1)
    (ha : 0 < a) (hb : a < b) (hb' : b < 1) :
    0 < fee a k μ b :=
  mul_pos (div_pos (unit_mul (ha.trans hb) hb' hμ)
    (unit_mul (ha.trans hb) hb' ((mul_le_of_le_one_right hk.le hμ).trans hk'.le)))
    (sub_pos.mpr ((div_lt_one (ha.trans hb)).mpr hb))

theorem raise (ha : 0 < a) (hab : a < b) (hbh : b < h) (hh : h < 1)
    (hk : 0 < k) (hk' : k < 1) (hp : 0 < μ) (hμ : μ ≤ m ^ 2) (hm : m ^ 2 ≤ 1) :
    fee a k (m ^ 2) h * fee a k μ b ≤ fee a k (m ^ 2) b * fee a k μ h := by
  have hb := ha.trans hab
  have ht := hb.trans hbh
  have hs := hbh.trans hh
  have hv := (mul_le_of_le_one_right hk.le hm).trans hk'.le
  have hw := mul_le_mul_of_nonneg_left hμ hk.le
  have h₁ := unit_mul hb hs hv
  have h₂ := unit_mul ht hh hv
  have h₃ := unit_mul hb hs (hw.trans hv)
  have h₄ := unit_mul ht hh (hw.trans hv)
  have he := mul_pos (sub_pos.mpr ((div_lt_one hb).mpr hab))
    (sub_pos.mpr ((div_lt_one ht).mpr (hab.trans hbh)))
  have hx := (mul_le_of_le_one_left hb.le ((mul_le_of_le_one_right
    (mul_pos hk hp).le hm).trans (hw.trans hv))).trans_lt hs
  have hz := sub_pos.mpr ((mul_lt_of_lt_one_right
    (mul_pos (mul_pos (mul_pos hk hp) (hp.trans_le hμ)) hb) hh).trans hx)
  have h :
      (1 - m ^ 2 * h) / (1 - k * m ^ 2 * h) * ((1 - μ * b) / (1 - k * μ * b)) ≤
      (1 - m ^ 2 * b) / (1 - k * m ^ 2 * b) * ((1 - μ * h) / (1 - k * μ * h)) := by
    rw [div_mul_div_comm,div_mul_div_comm,div_le_div_iff₀ (mul_pos h₂ h₃) (mul_pos h₁ h₄)]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hbh.le) (sub_nonneg.mpr hμ))
      (mul_pos (sub_pos.mpr hk') hz).le]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_right h he.le]

end
end SPR.N9.Crest
