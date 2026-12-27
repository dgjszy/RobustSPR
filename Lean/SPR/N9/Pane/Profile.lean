import SPR.N9.Pane.Order

/-!
# A uniform lower reading at the third upper contact
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

theorem loss_bound {a w : ℝ} {A W : ℕ} (hp : 0 < a) (hu : a < 1) (hw : 0 < w)
    (hh : w < 1) (i : Hi A a) (j : Hi W w) :
    Lo (Cell.loss A W) ((1-a)/(a+w*(1-a))) := by
  have he := upperJoin i j hu.le hh.le
  rw [show 1-(1-a)*(1-w) = a+w*(1-a) by ring] at he
  exact (i.comp hu.le).div he (add_pos hp (mul_pos hw (sub_pos.mpr hu)))

theorem rate_eq {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    rate w x = (1-1/(1+x))/(1/(1+x)+w*(1-1/(1+x))) := by
  have hp := one_div_pos.mpr (add_pos zero_lt_one hx)
  have ht := (div_lt_one (add_pos zero_lt_one hx)).mpr (lt_add_of_pos_right _ hx)
  have he := add_pos hp (mul_pos hw (sub_pos.mpr ht))
  unfold rate
  rw [div_eq_div_iff (by positivity) he.ne']
  field_simp
  ring

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem R : Lo r.R (span G) := by
  have hd := loss_bound G.tpos (G.tj.trans G.J1) G.wp G.w1 h.T h.w
  have hy := loss_bound G.Jpos G.J1 G.wp G.w1 h.J h.w
  have ha := (h.Z.comp (G.zb.trans G.b1).le).sub h.w G.wa.le
  rw [span,rate_eq G.dp G.wp,rate_eq G.yp G.wp]
  exact (hd.add hy).add ((ha.mul hd).mul hy)

theorem trimZ : Hi (min r.Z (cap unit r.R)) G.z :=
  h.Z.best (Hi.one.cross h.R G.zp.le (G.zb.trans G.b1).le h.short.le)

theorem sum {Z : ℕ} (hz : Hi Z G.z) :
    Hi (unit-down (r.m-high Z r.H) (r.j-r.T)) (G.μ + G.H) := by
  have u := (h.m.sub (hz.mul h.H) h.offset.le).mul (h.j.sub h.T G.tj.le)
  have e : (G.m-G.z*G.H)*(G.J-G.t) ≤ 1 := by
    linarith only [h.room,h.μp,G.Hp]
  exact (u.comp e).to (add_pos h.μp G.Hp).le (by linarith only [h.room])

theorem early : Fits G σ r.early :=
  {h with Z := h.trimZ
          H := h.H.best ((h.sum h.trimZ).to G.Hp.le (le_add_of_nonneg_left h.μp.le))
          limH := (min_le_left _ _).trans h.limH}

theorem space : Hi r.space (G.μ + G.H) := h.sum h.Z

theorem cashRoom : Hi r.room G.μ := by
  have u := h.space.sub h.h (le_add_of_nonneg_left h.μp.le)
  rwa [add_sub_cancel_right] at u
end Fits
end
end SPR.N9.Pane
