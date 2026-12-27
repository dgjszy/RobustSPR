import SPR.N9.Interval.Cubic

/-!
# Interior marks recover the Hermite data from the large square
-/

namespace SPR.N9.Interval

noncomputable section


open Polynomial Shift Origin SPR.N8 Filter

namespace Source

variable (B : Source)

/-- Determined by the eight nodes, apart from a positive constant. -/
def price (t : ℝ) := B.big.coeff 8 * (Vertical.line B.layout t) ^ 2 /
    (B.P.coeff 4 * Vertical.four B.layout t)

private theorem jet {t : ℝ} (ht : B.layout.c < t) (hd : t < B.layout.d)
    (hz : B.small.eval t = 0) :
    B.price t = B.width.eval t ∧ HasDerivAt B.price (B.width.derivative.eval t) t := by
  have hp := B.layout.cp.trans ht
  let A := taylor B.ε B.P
  have he (z : ℝ) : A.eval z = B.P.coeff 4 * Vertical.four B.layout z := by
    rw [show A = taylor B.ε B.P from rfl,taylor_eval,B.shifted_P]
  have ha : 0 < A.eval t := by
    rw [he]
    exact mul_pos B.valid.lead (mul_pos (mul_pos (mul_pos_of_neg_of_neg
      (sub_neg.mpr (B.layout.rc.trans ht)) (sub_neg.mpr ht)) (sub_pos.mpr hd))
        (sub_pos.mpr (hd.trans B.layout.dj)))
  have hmin : IsLocalMin (fun z ↦ B.small.eval z) t := by
    filter_upwards [lt_mem_nhds hp] with z hz'
    exact show B.small.eval t ≤ B.small.eval z from hz.le.trans ((B.ray false).2 _ hz'.le)
  have der := hmin.hasDerivAt_eq_zero (B.small.hasDerivAt t)
  have hh (z : ℝ) (hz' : 0 < A.eval z) :
      B.price z = B.small.eval z / A.eval z + B.width.eval z := by
    rw [price,← B.square,B.gap,← he,add_div,mul_div_cancel_left₀ _ hz'.ne']
  refine ⟨by rw [hh _ ha,hz,zero_div,zero_add],?_⟩
  have hm := ((B.small.hasDerivAt t).div (A.hasDerivAt t) ha.ne').add
    (B.width.hasDerivAt t)
  simp only [hz,der,zero_mul,sub_zero,zero_div,zero_add] at hm
  apply hm.congr_of_eventuallyEq
  filter_upwards [((A.hasDerivAt t).continuousAt.eventually (lt_mem_nhds ha))] with z hz'
  exact hh z hz'

/-- The two derivatives cannot average less than the secant. -/
theorem two_slopes :
    let u := B.layout.u
    let v := B.layout.v
    2 * (B.price v - B.price u) ≤ (v - u) * (deriv B.price u + deriv B.price v) := by
  obtain ⟨hu,du⟩ := B.jet B.layout.cu (B.layout.uv.trans B.layout.vd)
    ((moved B.Q B.ε B.u).trans (B.mid.zero _ _ (by decide) (by decide)))
  obtain ⟨hv,dv⟩ := B.jet (B.layout.cu.trans B.layout.uv) B.layout.vd
    ((moved B.Q B.ε B.v).trans (B.mid₂.zero _ _ (by decide) (by decide)))
  dsimp only
  linarith only [cubic_price B.good B.layout.up B.layout.uv hu hv du dv]

end Source

end
end SPR.N9.Interval

