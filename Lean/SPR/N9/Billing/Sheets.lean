import SPR.N9.Billing.Shares

/-!
# Two normalized differences, with their actual local minima
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


open Filter Topology

variable {y : ℝ}

theorem Q_id (hr : S.L.r < y) (hs : y < S.L.s) :
    S.L.Q.eval y = S.density y * S.G y := by
  rw [S.R.original (hs.trans (S.L.sv.trans S.L.vk)) hr.ne hs.ne',density,G,Frame.Resolution.G]
  have h₁ := sub_pos.mpr hr
  rw [mul_assoc _ (y - S.L.r),mul_add (y - S.L.r),mul_div_cancel₀ _ h₁.ne']

theorem changeE (_hr : S.L.r < y) (hs : y < S.L.s) :
    S.density y * ((S.L.s - y) * S.even y) = -S.L.X.eval y * S.E.eval y := by
  have ht := hs.trans S.L.su
  have hk := ht.trans (S.L.uv.trans S.L.vk)
  have hh := hk.trans S.L.kh
  have h₁ := S.L.θp
  have h₂ := S.wave ht
  have h₃ := sub_pos.mpr hk
  have h₄ := sub_pos.mpr (hh.trans S.L.hj)
  have h₅ := sub_pos.mpr (hh.trans (S.L.hj.trans S.L.jz))
  have h₆ := sub_pos.mpr (hh.trans S.L.hN)
  have h₇ := sub_pos.mpr (hh.trans (S.L.hN.trans (S.L.Nn.trans S.L.nW₄)))
  rw [density,even,Frame.bottom,S.L.weakX,← neg_sub S.L.s]
  field_simp

theorem changeO (hr : S.L.r < y) (hs : y < S.L.s) :
    S.density y * ((S.L.c - y) * S.odd y) = y * S.L.C.eval y * S.O.eval y := by
  have ht := hs.trans S.L.su
  have hk := ht.trans (S.L.uv.trans S.L.vk)
  have hh := hk.trans S.L.kh
  have h₀ := sub_pos.mpr hr
  have h₁ := S.L.θp
  have h₂ := S.wave ht
  have h₃ := sub_pos.mpr hk
  have h₄ := sub_pos.mpr hh
  have h₆ := sub_pos.mpr (hh.trans S.L.hN)
  have h₇ := sub_pos.mpr (hh.trans (S.L.hN.trans (S.L.Nn.trans S.L.nW₄)))
  rw [density,odd,ψ,Frame.bottom,S.L.weakC,← neg_sub S.L.c,← neg_sub S.L.z]
  field_simp

def diffK (y : ℝ) := S.G y - (S.L.s - y) * S.even y
def diffP (y : ℝ) := S.diffK y - (S.L.c - y) * S.odd y

theorem K_id (hr : S.L.r < y) (hs : y < S.L.s) :
    S.density y * S.diffK y = S.L.K.eval y := by
  rw [diffK,mul_sub,← S.Q_id hr hs,S.changeE hr hs,Frame.Q,Frame.K,S.L.sheet,S.L.sheet,
    E,Frame.E,Data.W,eval_sub]
  ring

theorem P_id (hr : S.L.r < y) (hs : y < S.L.s) :
    S.density y * S.diffP y = S.L.P.eval y := by
  rw [diffP,mul_sub,S.K_id hr hs,S.changeO hr hs,Frame.P,Frame.K,S.L.sheet,S.L.sheet,
    O,Frame.W,Data.W,eval_sub]
  ring

theorem P_min : S.diffP S.a = 0 ∧ IsLocalMin S.diffP S.a := by
  have he := (S.P_id S.L.ra S.L.as).trans (S.L.first.zero true false (by decide) (by decide))
  have hz := (mul_eq_zero.mp he).resolve_left (S.dens S.L.ra S.L.au).ne'
  refine ⟨hz,?_⟩
  filter_upwards [lt_mem_nhds S.L.ra,gt_mem_nhds S.L.as] with y hr hs
  rw [hz]
  apply nonneg_of_mul_nonneg_right _ (S.dens hr (hs.trans S.L.su))
  rw [S.P_id hr hs]
  exact (S.L.ok.sheet true false).nonneg _ (S.L.rp.trans hr).le

theorem K_min : S.diffK S.b = 0 ∧ IsLocalMin S.diffK S.b := by
  have hr := S.L.rb S.mark
  have hs := S.L.bs S.mark
  have he := (S.K_id hr hs).trans (S.mark.zero true true (by decide) (by decide))
  have hz := (mul_eq_zero.mp he).resolve_left (S.dens hr (hs.trans S.L.su)).ne'
  refine ⟨hz,?_⟩
  filter_upwards [lt_mem_nhds hr,gt_mem_nhds hs] with y hl hh
  rw [hz]
  apply nonneg_of_mul_nonneg_right _ (S.dens hl (hh.trans S.L.su))
  rw [S.K_id hl hh]
  exact (S.L.ok.sheet true true).nonneg _ (S.L.rp.trans hl).le

end Site

end
end SPR.N9.Billing

