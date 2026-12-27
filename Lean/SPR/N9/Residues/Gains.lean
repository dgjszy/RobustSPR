import SPR.N9.Residues.TailCross

/-!
# Gains for a quartic and for a balanced row
-/
namespace SPR.N9.Residues
noncomputable section

variable {a b r s h l : ℝ}

theorem gain_four {c : ℝ} (b : ℝ) (hr : a ≠ r) (hs : a ≠ s)
    (hh : a ≠ h) (hl : a ≠ l) :
    c * ((b-r)*(b-s)*(b-h)*(b-l)) =
      (edge a b r * edge a b s * edge a b h * edge a b l) *
        (c * ((a-r)*(a-s)*(a-h)*(a-l))) := by
  have he {t : ℝ} (ht : a ≠ t) : edge a b t * (a-t) = b-t := by
    unfold edge
    rw [← neg_sub t a, mul_neg,div_mul_cancel₀ _ (sub_ne_zero.mpr ht.symm),neg_sub]
  conv_rhs =>
    rw [show ∀ (x y z u p q v w : ℝ), x*y*z*u*(c*(p*q*v*w)) =
      c*((x*p)*(y*q)*(z*v)*(u*w)) from by intros; ring,
      he hr,he hs,he hh,he hl]

theorem balance_gain {x y u v X Y U V : ℝ}
    (hp : x * u ≠ 0) (h : x * u + a * y * v = 0)
    (k : X * x * (U * u) + b * (Y * y) * (V * v) = 0) :
    X * U * a = b * Y * V := by
  apply mul_right_cancel₀ hp
  linear_combination a * k - b * Y * V * h

theorem gain_left (hr : 0 < r) (ha : r < a) (hb : a < b) :
    b < edge a b r * a := by
  unfold edge
  rw [div_mul_eq_mul_div, lt_div_iff_of_neg (sub_neg.mpr ha)]
  linarith only [mul_pos hr (sub_pos.mpr hb)]

theorem gain_front (hr : a < r) (hs : r < s) (hb : s < b) :
    -edge a b s < -edge a b r := by
  unfold edge
  rw [neg_lt_neg_iff,div_lt_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr (hr.trans hs))]
  linarith only [mul_pos (sub_pos.mpr (hr.trans (hs.trans hb))) (sub_pos.mpr hs)]

end
end SPR.N9.Residues
