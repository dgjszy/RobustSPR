import SPR.N9.TerminalGap.Shape
import SPR.N9.TerminalGap.Station

/-!
# A forbidden increasing tail under three relative position tests
-/
namespace SPR.N9.TerminalGap
noncomputable section

variable {d y x z u : ℝ}

theorem lower_radius (hy : 0 < y)
    (hz : d ≤ z) (hu : d ≤ u) (h : 9 * x ≤ d)
    (hr : 1 / (y * y) < 2 * (1 / ((y + x) * (y + x))) + 5 * (1 / ((y + z) * (y + z))) +
      1 / ((y + u) * (y + u))) : 3 * x ≤ 2 * y := by
  by_contra! hn
  have scale (w r : ℝ) (hh : r*y ≤ w) (hp : 0 < r) :
      (1+r)^2 * (1/((y+w)*(y+w))) ≤ 1/(y*y) := by
    have hw : (1+r)*y ≤ y+w := by linarith only [hh]
    have h₁ : 0 < (1+r)*y := by positivity
    have hw' := h₁.trans_le hw
    rw [mul_one_div,div_le_div_iff₀ (mul_pos hw' hw') (mul_pos hy hy)]
    linarith only [pow_le_pow_left₀ h₁.le hw 2]
  have ha := scale x (2/3) (by linarith) (by norm_num)
  have hb := scale z 6 (by linarith) (by norm_num)
  have hc := scale u 6 (by linarith) (by norm_num)
  linarith only [ha,hb,hc,hr,one_div_pos.mpr (mul_pos hy hy)]

namespace Roots
variable (R : Roots) {q A V : ℝ}

theorem steep (hj : R.j < q) (hv : V ≤ 4 / q) (hg : R.Station q A V)
    (ha : 0 ≤ A) :
    ((q - R.j) - (R.j - R.m)) / ((q - R.j) + (R.j - R.m)) <
      2 * (q - R.j) * (1 / (q - R.d) - 1 / (q - R.b) + 1 / q) := by
  have hm := R.mj.trans hj
  have hd := R.dm.trans hm
  have hc := (R.cs.trans R.sd).trans hd
  have hb := R.bc.trans hc
  have h₁ := left R.pa (R.ab.trans hb)
  have h₂ := left (R.cs.trans R.sd) hd
  have hl : 2/(q-R.m) - 1/(q-R.j) < 2*(1/(q-R.d)-1/(q-R.b)+1/q) := by
    unfold Station at hg
    unfold invAt at h₁ h₂ hg
    simp only [sub_zero,div_eq_mul_inv] at h₁ h₂ hg hv ⊢
    linarith only [h₁,h₂,hg,hv,ha]
  have hy := sub_pos.mpr hj
  apply lt_of_eq_of_lt _ (show (q-R.j)*(2/(q-R.m)-1/(q-R.j)) <
      2*(q-R.j)*(1/(q-R.d)-1/(q-R.b)+1/q) from
    by linarith only [mul_lt_mul_of_pos_left hl hy])
  rw [sub_add_sub_cancel]
  have h₃ := sub_pos.mpr hm
  field_simp
  ring

end Roots
end
end SPR.N9.TerminalGap
