import SPR.N9.Fall.Cubic

/-!
# Monotonicity of a weighted two-point difference
-/

namespace SPR.N9.Fall

noncomputable section

namespace Cubic

variable (A : Cubic)


def portion (z x : ℝ) := (x-A.v)/(x-z)

private theorem change {x y z : ℝ} (hz : z ≤ A.v) (hx : A.v < x) (hy : x < y)
    (p : ℝ) :
    (p/(x-z)-p/(y-z)) * ((x-A.v)*(y-A.v)/(y-x)) =
    p*(A.portion z x * A.portion z y) := by
  have h₁ := sub_pos.mpr (hz.trans_lt hx)
  have h₂ := sub_pos.mpr (hz.trans_lt (hx.trans hy))
  have h₃ := sub_pos.mpr hy
  unfold portion
  field_simp
  ring

theorem falls_iff {x y : ℝ} (hx : A.v < x) (hy : x < y) :
    A.value y < A.value x ↔
      A.back < A.front*(A.portion A.e x * A.portion A.e y) +
        A.mid*(A.portion A.u x * A.portion A.u y) := by
  have ht := hx.trans hy
  have hp : 0 < (x-A.v)*(y-A.v)/(y-x) :=
    div_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr ht)) (sub_pos.mpr hy)
  rw [← sub_pos,← mul_pos_iff_of_pos_right hp,A.expand hx,A.expand ht]
  have hv := A.change le_rfl hx hy A.back
  simp only [portion,div_self (sub_pos.mpr hx).ne',div_self (sub_pos.mpr ht).ne',
    mul_one] at hv
  rw [← A.change A.ev.le hx hy,← A.change A.uv.le hx hy]
  constructor <;> intro h <;> linarith only [h,hv]

private theorem increase {x y a b z : ℝ} (hz : z < A.v) (hx : A.v < x) (hy : x < y)
    (h₁ : x < a) (h₂ : y < b) :
    A.portion z x * A.portion z y < A.portion z a * A.portion z b := by
  have hm {s t : ℝ} (hs : A.v < s) (h : s < t) : A.portion z s < A.portion z t := by
    apply (div_lt_div_iff₀ (sub_pos.mpr (hz.trans hs))
      (sub_pos.mpr (hz.trans (hs.trans h)))).mpr
    linarith only [mul_pos (sub_pos.mpr hz) (sub_pos.mpr h)]
  have hp {s : ℝ} (hs : A.v < s) : 0 < A.portion z s :=
    div_pos (sub_pos.mpr hs) (sub_pos.mpr (hz.trans hs))
  exact mul_lt_mul (hm hx h₁) (hm (hx.trans hy) h₂).le (hp (hx.trans hy)) (hp (hx.trans h₁)).le

/-- No order between the two interior arguments is required. -/
theorem move {x y a b : ℝ} (hx : A.v < x) (hy : x < y) (h₁ : x < a) (h₂ : y < b)
    (hab : a < b) (h : A.value y < A.value x) : A.value b < A.value a := by
  rw [A.falls_iff (hx.trans h₁) hab]
  exact ((A.falls_iff hx hy).mp h).trans (add_lt_add
    (mul_lt_mul_of_pos_left (A.increase A.ev hx hy h₁ h₂) A.front_pos)
    (mul_lt_mul_of_pos_left (A.increase A.uv hx hy h₁ h₂) A.mid_pos))

end Cubic

end
end SPR.N9.Fall

