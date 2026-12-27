import SPR.N9.Trim115.Ask

/-!
# Bounding the two head ratios uniformly through the fifth band
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Recover115
variable {D : Frame} (F : D.Fifth)

def mild :=
  (F.u-D.α)/F.u*((F.u-D.s)/(F.u-D.η))*firstRatio (D := D)

def strong :=
  (F.u-D.α)/(F.u-F.ε)*((F.u-D.s)/(F.u-F.ξ))*firstRatio (D := D)

theorem au : D.α < F.u := D.ατ.trans (D.τi.trans F.iu)
theorem eu : D.η < F.u := (D.ηb.trans (D.bc.trans (D.cπ.trans D.πi))).trans F.iu
theorem up : 0 < F.u := D.αp.trans F.au
theorem xu : F.ξ < F.u := F.xp.trans (D.πi.trans F.iu)

theorem ratio_pos : 0 < firstRatio (D := D) :=
  div_pos (sub_pos.mpr (D.rs'.trans D.sβ')) (sub_pos.mpr (cb (D := D)))

theorem mild_pos (hs : D.s < F.u) : 0 < F.mild :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr F.au) F.up)
    (div_pos (sub_pos.mpr hs) (sub_pos.mpr F.eu))) ratio_pos

theorem strong_pos (hs : D.s < F.u) : 0 < F.strong :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr F.au) (sub_pos.mpr (F.e0.trans F.up)))
    (div_pos (sub_pos.mpr hs) (sub_pos.mpr F.xu))) ratio_pos

private theorem move {a b u v : ℝ} (ha : a < b) (hb : b < u) (hu : u < v) :
    (u-b)/(u-a) < (v-b)/(v-a) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (ha.trans hb)) (sub_pos.mpr (ha.trans (hb.trans hu)))]
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hu)]

theorem mild_lt (hs : D.s < F.u) : F.mild < F.base := by
  have h := move D.αp F.au F.uv
  simp only [sub_zero] at h
  have he := move (D.ηb.trans (D.bc.trans D.cs)) hs F.uv
  exact mul_lt_mul_of_pos_right (mul_lt_mul h he.le
    (div_pos (sub_pos.mpr hs) (sub_pos.mpr F.eu))
    (div_pos (sub_pos.mpr F.av) F.vp).le) ratio_pos

theorem strong_lt (hs : D.s < F.u) (hx : F.ξ < D.s) : F.strong < F.head := by
  have h := move (F.e0.trans D.αp) F.au F.uv
  have he := move hx hs F.uv
  have hh : firstRatio (D := D) < (F.v-D.r)/(F.v-D.c) := by
    rw [firstRatio,div_lt_div_iff₀ (sub_pos.mpr (cb (D := D))) (sub_pos.mpr F.cv)]
    linarith only [mul_pos (sub_pos.mpr (D.ra.trans (D.ab'.trans D.bc))) (sub_pos.mpr F.vb)]
  have hu := mul_lt_mul h he.le (div_pos (sub_pos.mpr hs) (sub_pos.mpr F.xu))
    (div_pos (sub_pos.mpr F.av) (sub_pos.mpr (F.e0.trans F.vp))).le
  refine (mul_lt_mul hu hh.le ratio_pos ((mul_pos
    (div_pos (sub_pos.mpr F.au) (sub_pos.mpr (F.e0.trans F.up)))
    (div_pos (sub_pos.mpr hs) (sub_pos.mpr F.xu))).trans hu).le).trans_eq ?_
  unfold head
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end SPR.N9.Twelve.Frame.Fifth
