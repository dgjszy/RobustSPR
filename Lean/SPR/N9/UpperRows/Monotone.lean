import SPR.N9.UpperRows.Three

/-!
# The true physical zero in the increasing front factor
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem front_lower :
    M.front M.w M.η M.B < M.front M.w M.ξ M.A := by
  have hb := M.BL.trans M.Lw
  have he := M.ηw
  have ha := M.AB.trans hb
  have hx := M.ξA.trans ha
  have h₁ := (Tag.up he).mul (Tag.up hb)
  have h₂ := (Tag.up hx).mul (Tag.up ha)
  have hm : (M.w-M.η)*(M.w-M.B) < (M.w-M.ξ)*(M.w-M.A) := by
    linarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr M.first_two),
      mul_pos (sub_pos.mpr (M.ξA.trans M.AB)) (sub_pos.mpr M.AB)]
  unfold front
  linarith only [h₁.compare h₂ (mul_pos (sub_pos.mpr he) (sub_pos.mpr hb)) hm]

theorem unshifted {a b c x y : ℝ} (ha : 0 ≤ a) (hb : a < b)
    (hc : a+b < c) (hx : c < x) (hy : x < y) :
    Real.log x + gap c x + gap a y + gap b y <
    Real.log y + gap c y + gap a x + gap b x := by
  have hp := ha.trans_lt hb
  have he := (le_add_of_nonneg_left ha).trans_lt hc
  have hh := he.trans hx
  have hi := hp.trans hh
  have hz := hi.trans hy
  have hk := hb.trans hh
  have h₁ := (((Tag.same hi).mul (Tag.up hx)).mul (Tag.up (hk.trans hy))).mul
    (Tag.up (hh.trans hy))
  have h₂ := (((Tag.same hz).mul (Tag.up (hx.trans hy))).mul (Tag.up hk)).mul (Tag.up hh)
  apply h₁.compare h₂ (mul_pos (mul_pos (mul_pos hi (sub_pos.mpr hx))
    (sub_pos.mpr (hk.trans hy))) (sub_pos.mpr (hh.trans hy)))
  have hs := mul_pos (mul_pos (mul_pos hi hz) (sub_pos.mpr hc)) (sub_pos.mpr hy)
  have ht := mul_nonneg (mul_nonneg ha hp.le)
    (mul_pos (sub_pos.mpr hy) (add_pos (sub_pos.mpr hx) hz)).le
  linarith only [hs,ht]

theorem front_rises {t : ℝ} (ht : M.w ≤ t) (hm : t < M.m) :
    M.front t M.ξ M.A - gap M.a t < M.front M.m M.ξ M.A - gap M.a M.m := by
  have hg := M.gw.trans_le ht
  have hr := M.rρ.trans (M.ρη.trans (M.ηu.trans M.uc))
  have h₁ := cross hr (M.cg.trans hg) hm
  have h₂ := cross (M.ρη.trans M.ηξ) (M.ξs.trans (M.sg.trans hg)) hm
  have h₃ := cross (M.sv.trans M.vd) (M.dg.trans hg) hm
  have ha := M.ar.trans M.rρ
  have h₄ := unshifted M.init (ha.trans M.ρπ)
    ((add_lt_add_left ha M.π).trans (M.wide_i.trans M.iA)) (M.Af.trans (M.fg.trans hg)) hm
  unfold front
  linarith only [h₁,h₂,h₃,h₄]

end
end SPR.N9.LastSeven.Face
