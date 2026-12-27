import SPR.N8.Bounds566.CostPass
import SPR.N8.Bounds566.Switch
import SPR.N8.Bounds566.Lift
import SPR.N8.Projection566.Endpoints

/-!
# Two endpoint checks for the inverse gain on a closed interval
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem single (h : Fits A b) {j l : ℕ} {y : ℝ} (hy : Lo l y)
    (hu : y ≤ 1) (ht : A.g * val j < 1) :
    Lo (b.single l j) (A.invf y (val j)) := by
  have h₀ := Hi.self j
  have h₁ := Lo.self j
  have he {x : ℝ} (hx : x ≤ 1) :=
    (mul_le_mul_of_nonneg_right (hx.trans A.g1.le) (nn j)).trans_lt ht
  have ha := he (A.ra.trans A.a1).le
  have hc := he A.c1.le
  have hb := he hu
  have hr := ((h.R.mul h₀).comp ha.le).mul ((h.G.mul h₀).comp ht.le)
  have hs := ((h.c₀.mul h₁).comp hc.le).mul ((hy.mul h₁).comp hb.le)
  exact hr.div hs (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hb))

theorem gain (h : Fits A b) {j l : ℕ} {y t : ℝ} (hy : Lo l y)
    (hu : y ≤ 1) (hr : A.r ≤ y) (ht : A.X ≤ t) (hj : Hi j t)
    (hp : 0 < A.invf y t) : Lo (b.gain l j) (A.invf y t) := by
  unfold Cell.gain
  split
  · rename_i hv
    have h₁ := ((h.G.mul (Hi.self j)).le.trans_lt (vlt.mpr hv)).trans_eq vone
    have hx := h.x.le.trans (ht.trans hj.le)
    have h₀ := (mul_le_mul_of_nonneg_left hx A.gp.le).trans_lt h₁
    have he {x : ℝ} (hs : x ≤ 1) :=
      (mul_le_mul_of_nonneg_right (hs.trans A.g1.le) (nn j)).trans_lt h₁
    have hl := (h.single hy hu h₀).drop (min_le_left _ (b.single l j))
    have hh := (h.single hy hu h₁).drop (min_le_right (b.single l b.x) _)
    exact Gain.endpoints (A.ra.trans (A.ae.trans (A.eb.trans A.bc))).le hr A.rp.le
      (nn _) (h.x.le.trans ht) hj.le (he (A.ra.trans A.a1).le) (he A.c1.le) (he hu)
      hl.le hh.le
  · exact Lo.zero hp.le

theorem F (h : Fits A b) : Lo b.F (A.invf A.e A.X) :=
  h.gain h.e A.e1.le (A.ra.trans A.ae).le le_rfl h.X A.Fp

theorem chi (h : Fits A b) : Lo b.chi (A.invf 1 A.V) :=
  h.gain Lo.one le_rfl (A.ra.trans A.a1).le A.XV.le h.T A.invp

theorem alpha (h : Fits A b) : Lo b.alpha A.alpha := h.share.mul h.F

end Fits

end
end SPR.N8.Bounds566
