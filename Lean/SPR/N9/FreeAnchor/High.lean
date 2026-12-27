import SPR.N9.FreeAnchor.Low
import SPR.N9.NearAngle.Exit

/-!
# The fourth contact lies strictly on the upper side of the affine root difference
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def diffRoot (t : ℝ) := (t - V.r) * (t - V.s) - (t - V.c) * (t - V.ξ)
def speed := V.c + V.ξ - V.r - V.s
def modulus (t : ℝ) := (t - V.α) / ((t - V.c) * (t - V.ξ))

theorem high_at_zero (hu : V.u = 0) : 1 < V.U 0 :=
  lt_of_not_ge fun e => V.no_low (V.low_test hu e)

theorem diff_positive (hu : V.u = 0) : 0 < V.diffRoot 0 := by
  have hs := V.su.trans_eq hu
  have hp := mul_pos (sub_pos.mpr (V.cs0 hs)) (sub_pos.mpr (V.dist0 hs))
  exact sub_pos.mpr ((one_lt_div hp).mp (V.high_at_zero hu))

theorem root_linear (x y : ℝ) :
    V.diffRoot x - V.diffRoot y = V.speed * (x - y) := by
  unfold diffRoot speed
  ring

theorem negative_s : V.diffRoot V.s < 0 := by
  rw [diffRoot,sub_self,mul_zero,zero_sub]
  exact neg_neg_of_pos (mul_pos (sub_pos.mpr V.cs) (sub_pos.mpr V.ξs))

theorem curve_eq {t : ℝ} (ht : V.s < t) :
    V.curve t = t - V.α + V.diffRoot t * V.modulus t := by
  have hc := sub_pos.mpr (V.cs.trans ht)
  have hi := sub_pos.mpr (V.ξs.trans ht)
  unfold curve U diffRoot modulus
  field_simp
  ring

theorem modulus_pos {t : ℝ} (ht : V.s < t) : 0 < V.modulus t :=
  div_pos (sub_pos.mpr (V.αr.trans (V.rc.trans (V.cs.trans ht))))
    (mul_pos (sub_pos.mpr (V.cs.trans ht)) (sub_pos.mpr (V.ξs.trans ht)))

theorem modulus_anti {t : ℝ} (ht : V.s < t) (hq : t < V.q) : V.modulus V.q < V.modulus t := by
  have hc := sub_pos.mpr (V.cs.trans ht)
  have hi := sub_pos.mpr (V.ξs.trans ht)
  have hh := sub_pos.mpr (V.cs.trans (ht.trans hq))
  have hr : (V.q - V.α) / (V.q - V.c) < (t - V.α) / (t - V.c) := by
    rw [div_lt_div_iff₀ hh hc]
    linarith only [mul_pos (sub_pos.mpr hq) (sub_pos.mpr (V.αr.trans V.rc))]
  rw [modulus,modulus,← div_div,← div_div]
  exact (div_lt_div_of_pos_left
    (div_pos (sub_pos.mpr (V.α0.trans V.qp)) hh) hi (sub_lt_sub_right hq _)).trans
    (div_lt_div_of_pos_right hr hi)

end SPR.N9.FreeRate.View
end
