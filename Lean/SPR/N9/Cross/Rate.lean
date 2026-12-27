import SPR.N9.Cross.Upper
import SPR.N8.Fourth.Contact

/-!
# Logarithmic derivatives at both true lower contacts
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open SPR.N8.Fourth Filter Topology

variable {z g : ℝ}

private theorem P_rate (hs : L.s < z) (hh : z < L.h) :
    Rate z (fun t ↦ -L.P.eval t)
      (1 / (z - L.r) + 1 / (z - L.s) + 1 / (z - L.h) + 1 / (z - L.l)) := by
  have hr := L.rc.trans (L.cb.trans (L.bs.trans hs))
  have hl := hh.trans (L.hm.trans (L.mp.trans L.pl))
  have he (t : ℝ) : -L.P.eval t =
      -L.P.coeff 4 * ((L.r - t) * (L.s - t) * (L.h - t) * (L.l - t)) := by
    rw [L.ok.weak_eval]
    change -(_*((t - L.r) * (t - L.s) * (t - L.h) * (t - L.l))) = _
    ring
  simp_rw [he]
  simpa only [zero_add] using (Rate.constant (-L.P.coeff 4)).mul
    ((((Rate.linear hr.ne').mul (Rate.linear hs.ne')).mul (Rate.linear hh.ne)).mul
      (Rate.linear hl.ne))

private theorem K_rate (hs : L.s < z) (hh : z < L.h) (hg : L.Pole g) :
    Rate z (fun t ↦ L.K.eval t)
      (2 * (1 / (z - L.a) + 1 / (z - L.b) + 1 / (z - L.m) + 1 / (z - L.p)) + 1 / (z + g)) := by
  have hb := L.bs.trans hs
  have ha := L.ab.trans hb
  have hm := hh.trans L.hm
  have hp := hm.trans L.mp
  have hz := L.low.pos.trans ha
  have he (t : ℝ) : L.K.eval t =
      ((L.a - t) * (L.b - t) * (L.m - t) * (L.p - t)) ^ 2 * (L.K.coeff 9 * (t + g)) := by
    conv => lhs; rw [hg.identity]
    simp only [Relay.quad,eval_mul,eval_pow,eval_sub,eval_add,eval_X,eval_C]
    rw [show (t - L.a) * (t - L.b) * (t - L.m) * (t - L.p) =
      (L.a - t) * (L.b - t) * (L.m - t) * (L.p - t) by ring]
  have hr : Rate z (fun t ↦ t + g) (1 / (z + g)) := by
    unfold Rate
    rw [mul_div_cancel₀ _ (add_pos hz hg.pos).ne']
    exact (hasDerivAt_id' z).add_const g
  simp_rw [he]
  simpa only [zero_add] using
    ((((Rate.linear ha.ne').mul (Rate.linear hb.ne')).mul (Rate.linear hm.ne)).mul
      (Rate.linear hp.ne)).square.mul ((Rate.constant (L.K.coeff 9)).mul hr)

theorem equality (hs : L.s < z) (hh : z < L.h) (hz : 0 < z) (hg : L.Pole g)
    (hq : L.Q.eval z = 0) (hp : 0 < L.P.eval z) :
    2 * (1 / (z - L.a) + 1 / (z - L.b) + 1 / (z - L.m) + 1 / (z - L.p)) + 1 / (z + g) =
      1 / (z - L.r) + 1 / (z - L.s) + 1 / (z - L.h) + 1 / (z - L.l) +
        L.E.derivative.eval z / L.E.eval z := by
  have hw : 0 < L.E.eval z := L.ok.pos _ _ hz
  have he : Rate z (fun t ↦ L.E.eval t) (L.E.derivative.eval z / L.E.eval z) := by
    unfold Rate
    rw [mul_div_cancel₀ _ hw.ne']
    exact L.E.hasDerivAt _
  have hc : L.K.eval z = L.P.eval z * L.E.eval z := by
    rw [L.KQ,eval_add,eval_mul,hq,zero_add]
  have hj : L.K.eval z+ -L.P.eval z * L.E.eval z = 0 := by rw [hc]; ring
  have hm : IsLocalMin (fun t ↦ L.K.eval t+ -L.P.eval t * L.E.eval t) z := by
    filter_upwards [lt_mem_nhds hz] with t ht
    rw [hj,L.KQ,eval_add,eval_mul]
    have hn : 0 ≤ L.Q.eval t := (L.ok.sheet _ _).nonneg t ht.le
    linarith only [hn]
  exact (L.K_rate hs hh hg).equal ((L.P_rate hs hh).mul he) hm hj
    (hc.symm ▸ mul_pos hp hw)
end Frame

end
end SPR.N9.Cross

