import SPR.N9.Crest.Replace
import SPR.N9.Projection.Curve

/-!
# The projected angle for arbitrary positive gain
-/
namespace SPR.N9.Crest
noncomputable section

variable {a k μ b h s m c z : ℝ}

theorem cross_down {f g x y u v : ℝ} (hg : 0 < g) (hx : 0 < x) (hu : 0 < u)
    (h : f * u < g * v) (he : y * g ≤ x * f) : y * u < x * v := by
  apply lt_of_mul_lt_mul_left _ hg.le
  linarith only [mul_le_mul_of_nonneg_right he hu.le,mul_lt_mul_of_pos_left h hx]

theorem secant_eq (hb : m ^ 2 * b < 1) (ht : m * s * h < 1) (hu : m * s * b < 1) :
    peak s m h - peak s m b =
      (h - b) * peak s m b * Projection.curve h s (m ^ 2 * b) m := by
  have h₁ := sub_pos.mpr hb
  have h₂ := sub_pos.mpr ht
  have h₃ := sub_pos.mpr hu
  rw [peak,peak,Projection.curve,mul_comm h s,mul_right_comm s h,mul_comm s m]
  have h₄ : 0 < 1 - m * h * s := by linarith only [ht]
  field_simp
  ring

theorem secant (ha : 0 < a) (hab : a < b) (hbh : b < h) (hh : h < 1)
    (hk : 0 < k) (hk' : k < 1) (hp : 0 < μ) (hμ : μ ≤ m ^ 2)
    (hm : m ^ 2 ≤ 1) (he : m * s * b < 1) (hf : m * s * h < 1)
    (hs : b * h * s ^ 2 = k * a) (hc : 0 < c) (hz : 0 ≤ z)
    (hd : fee a k μ h * ((c + h) * (z + b)) < fee a k μ b * ((c + b) * (z + h))) :
    Projection.curve h s (m ^ 2 * b) m * (c + h) * (z + b) < c - z := by
  have hb := ha.trans hab
  have ht := hbh.trans hh
  have h₁ := fee_pos hk hk' hm ha hab ht
  have h₂ := fee_pos hk hk' (hμ.trans hm) ha hab ht
  have hu := mul_pos (add_pos hc (hb.trans hbh)) (add_pos_of_nonneg_of_pos hz hb)
  have hj := peak_pos hm hb ht he
  have hr := cross_down h₂ h₁ hu hd (raise ha hab hbh hh hk hk' hp hμ hm)
  have hl := cross_down h₁ hj hu hr (swap ha hab hbh hh hk hk' hm he hf hs)
  have hw := secant_eq (sub_pos.mp (unit_mul hb ht hm)) hf he
  apply lt_of_mul_lt_mul_left _ (mul_pos (sub_pos.mpr hbh) hj).le
  have hw' := congrArg (fun t => t * ((c + h) * (z + b))) hw
  dsimp only at hw'
  linarith only [hl,hw']

end
end SPR.N9.Crest
