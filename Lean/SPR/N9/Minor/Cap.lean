import SPR.N9.Minor.Three
import SPR.N9.Minor.Top

/-!
# The same width pays for both high terms of the mixed minor
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

theorem lower_K : L.site.factor * L.M L.f < L.site.K L.a := by
  have he := L.site.cost L.a
  rw [L.sum_eq,L.shift,L.shiftF] at he
  apply lt_of_mul_lt_mul_left _ L.site.ep.le
  rw [he]
  have h₁ := L.at_v.trans (mul_lt_mul_of_pos_left L.Mv (sub_pos.mpr L.ηv))
  have h₂ := mul_lt_mul_of_pos_left L.at_f L.site.factor_pos
  change (L.f - L.v) * (L.site.factor * L.M L.f) < _
  linarith only [h₁,h₂]

theorem Kp : 0 < L.site.K L.a := (mul_pos L.site.factor_pos L.Mf).trans L.lower_K

theorem upper_sum : Site.sum₅ L.a < (L.b + 1) * L.site.K L.a := by
  rw [L.sum_eq,← L.bv]
  exact L.at_v.trans (mul_lt_mul_of_pos_left (L.Mv.trans L.lower_K)
    (sub_pos.mpr L.ηv) |>.trans (mul_lt_mul_of_pos_right
      (sub_lt_self L.v (L.ok.zpos true false 0)) L.Kp))

def Hcost := edge L.site.x L.site.y L.site.e

theorem main_cost : L.Hcost * (L.a 3 + (3 + 2 * L.site.e + 2 * (L.w - L.f)) * L.a 4) <
    L.site.x * L.site.y * L.site.K L.a := by
  rw [show 3 + 2 * L.site.e = 1 + 2 * (L.f - L.b) by rw [← L.Feq,Site.F]; ring]
  apply (mul_lt_mul_of_pos_left (L.top_price.trans L.Mfar) L.site.edge_pos).trans
  rw [show edge L.site.x L.site.y L.site.e *
      (L.site.x * L.site.y * (1 + L.site.e * L.site.z) * L.M L.f) =
      L.site.x * L.site.y * (L.site.factor * L.M L.f) by unfold Site.factor; ring]
  exact mul_lt_mul_of_pos_left L.lower_K (mul_pos L.site.xp L.site.yp)

theorem paid : 2 * (L.w - L.f) * L.Hcost * L.a 4 < L.site.up L.a := by
  unfold Site.up Hcost
  have h := L.main_cost
  unfold Hcost at h
  linarith only [h]

theorem allowed : L.site.Allowed L.a := by
  have hh : 0 < L.Hcost := L.site.edge_pos
  have ha := L.paid
  have hc := L.upper_sum.le
  refine ⟨fun i _ ↦ L.an i,?_,?_,?_,?_⟩
  · exact (mul_nonneg (mul_pos (mul_pos (by norm_num) (sub_pos.mpr L.fw)) hh).le
      (L.an 4)).trans ha.le
  · have he := mul_le_mul_of_nonneg_left ha.le L.site.yp.le
    rw [show L.site.y * (2 * (L.w - L.f) * L.Hcost * L.a 4) = 2 * L.Hcost * L.a 4 by
      change 1 / (L.w - L.f)*_ = _
      have hp := sub_pos.mpr L.fw
      field_simp] at he
    exact sub_nonneg.mpr he
  · linarith only [mul_le_mul_of_nonneg_right L.paid₃ L.Kp.le,
      mul_le_mul_of_nonneg_left hc (L.an 3)]
  · linarith only [mul_le_mul_of_nonneg_right L.paid₄ L.Kp.le,
      mul_le_mul_of_nonneg_left hc (L.an 4)]

def R := L.site.ratio L.a (L.b - L.c) L.wts

theorem sats : L.site.Satisfies L.R := by
  apply L.site.model (sub_pos.mpr L.cb) L.allowed _ (fun i _ ↦ (L.wts_pos i).le) (L.wts_pos 0)
  rw [L.sum_eq]
  exact L.odd.pos _ L.vp
end Frame

end
end SPR.N9.Minor

