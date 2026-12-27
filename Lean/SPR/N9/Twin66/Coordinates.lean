import SPR.N9.Twin66.Gaps

/-!
# A single choice of distances for all interpolants
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

namespace Marked
variable (T : Marked L) (I : Plot L)

include T in
theorem vl : 1 < L.l-L.v := T.unit ▸ (sub_lt_sub_right L.pl L.v)

def distances : Gaps where
  V := L.v
  A := L.v-L.τ
  b := L.v-I.β
  d := L.v-L.u
  X := L.x-L.v
  Y := L.y-L.v
  H := L.h-L.v
  M := T.m-L.v
  ω := I.Ω-L.v
  ℓ := 1/(L.l-L.v)
  w := 1/(L.w-L.v)
  i := 1/(I.W-L.v)
  q := 1/(I.Z-L.v)
  σ := I.g/(L.v+I.g)
  ζ := 1+L.W.coeff 4
  dp := sub_pos.mpr L.uv
  db := sub_lt_sub_left I.βu _
  bA := sub_lt_sub_left I.τβ _
  AV := sub_lt_self _ L.τp
  xp := sub_pos.mpr L.vx
  xy := sub_lt_sub_right L.xy _
  yh := sub_lt_sub_right L.yh _
  hm := sub_lt_sub_right T.hm _
  mp := (sub_lt_sub_right T.mp _).trans_eq T.unit
  yo := sub_lt_sub_right I.yΩ _
  op := (sub_lt_sub_right I.Ωp _).trans_eq T.unit
  ip := one_div_pos.mpr (sub_pos.mpr (L.vp.trans I.pW))
  iw := one_div_lt_one_div_of_lt (sub_pos.mpr (L.vp.trans L.pw)) (sub_lt_sub_right I.wW _)
  iq := one_div_lt_one_div_of_lt (sub_pos.mpr (L.vp.trans I.pZ)) (sub_lt_sub_right I.ZW _)
  ql := one_div_lt_one_div_of_lt (sub_pos.mpr L.vl) (sub_lt_sub_right I.lZ _)
  l1 := (div_lt_one (sub_pos.mpr L.vl)).mpr T.vl
  sp := div_pos I.gp (add_pos L.vpos I.gp)
  s1 := (div_lt_one (add_pos L.vpos I.gp)).mpr (lt_add_of_pos_left _ L.vpos)
  z1 := le_add_of_nonneg_right (L.ok.widths true 4)

theorem e_eq : (T.distances I).e = L.u-I.β := by
  simp only [Gaps.e,distances]
  ring

theorem g_eq : (T.distances I).g = I.g₀ := by
  rw [Gaps.g,T.e_eq]
  simp only [distances,Plot.g₀]
  ring

theorem radius : (T.distances I).R = Chord66.radius I := by
  have hz := sub_pos.mpr (L.vp.trans I.pZ)
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  simp only [Gaps.R,Gaps.a,distances,Chord66.radius,Plot.b]
  field_simp
  ring

end Marked

end
end SPR.N9.Twin66
