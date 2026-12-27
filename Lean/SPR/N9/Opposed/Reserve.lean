import SPR.N9.Opposed.Cubic

/-!
# Transfer a scalar lower bound to the actual third derivative
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Ends

variable {h : Window} (e : Ends h) {w : Weights}


def rem (j : ℝ) :=
  2*e.m^2*(e.Y-e.m)+2*h.p^2*(e.Y-h.p)-e.H*e.L*e.Y+j*e.X₂

def term (j d : ℝ) :=
  e.rem j + (e.Y-j)*(-1+e.a-e.a^2/4+d*e.a)+(-1+e.a^2-2*e.a^3/5+d*e.a^2)

theorem gain (J : e.Data w) : 3/2 < w.first h.T + e.δ := by
  rw [J.rate]
  linarith only [J.head,h.AC,e.Ca,e.linear]

theorem reserve (J : e.Data w) {j d : ℝ}
    (hj : j ≤ 3 / 2 * (w.first h.T - 1 / 2)) (ht : h.T / 2 ≤ e.Y - j)
    (hd : d ≤ e.δ) (hl : d ≤ 1) (hr : 0 ≤ e.term j d) :
    0 < (e.k₁ w-h.cut)*3*e.k₂ w+2*e.k₃ w := by
  have hf := e.quadratic' J.rate hd hl J.a_low
  have hg := e.cubic' J.rate hd hl J.a_low
  have hi : 0 < e.Y-j := lt_of_lt_of_le (half_pos h.tp) ht
  have hv : (e.Y-j)*e.k₂ w < e.k₃ w := by
    have hh : e.H^3+e.L^3-2*e.m^3-2*h.p^3-(e.Y-j)*e.X₂ = e.rem j := by
      unfold rem X₂ Y
      ring
    unfold term at hr
    unfold k₂ k₃
    linarith only [hr,hh,mul_lt_mul_of_pos_left hf hi,hg,w.ceiling h.tp ht]
  have hm : 0 < 3*(e.k₁ w-h.cut)+2*(e.Y-j) := by
    unfold k₁ Window.cut Y
    linarith only [hj,e.Hb,e.LP,e.Ar,e.aq.trans e.qs,h.AC,e.Ca]
  linarith only [hv,mul_nonneg hm.le J.curvature]

theorem spread :
    e.H * e.L ≤ (e.Y-h.p)*h.p := by
  unfold Y
  linarith only [mul_pos (sub_pos.mpr e.LP) (sub_pos.mpr e.pm')]

theorem variance : e.X₂ = e.Y^2-2*e.H*e.L-2*e.m^2-2*h.p^2 := by
  unfold X₂ Y
  ring

def reduced (j : ℝ) :=
  2*e.m^2*(e.Y-e.m)+2*h.p^2*(e.Y-h.p)-(e.Y-h.p)*h.p*e.Y+
  j*(e.Y^2-2*(e.Y-h.p)*h.p-2*e.m^2-2*h.p^2)

theorem reduce {j : ℝ} (hj : 0 ≤ e.Y + 2 * j) : e.reduced j ≤ e.rem j := by
  unfold reduced rem
  rw [e.variance]
  linarith only [mul_le_mul_of_nonneg_right e.spread hj]

end Ends

end
end SPR.N9.Opposed

