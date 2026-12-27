import SPR.N9.Cross.Rate
import SPR.N9.Cross.Saving
import SPR.N9.Cross.Double

/-!
# From the two original double roots to the directional price bound
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

variable {g z : ℝ}

theorem row (hs : L.s < z) (hh : z < L.h) (hz : 0 < z) (hg : L.Pole g)
    (hq : L.Q.eval z = 0) (hp : 0 < L.P.eval z) :
    2 * (L.v / (z - L.a)) + 2 * (L.v / (z - L.b)) + L.v / (z- -g) - L.v / (z - L.r)-
      L.v / (z - L.s) + L.v / (L.h - z) + L.v / (L.l - z)-
      2 * (L.v / (L.m - z)) - 2 * (L.v / (L.p - z)) = Cone.rate L.E L.v z := by
  have h := L.equality hs hh hz hg hq hp
  rw [← neg_sub L.m z,← neg_sub L.p z,← neg_sub L.h z,← neg_sub L.l z,
    div_neg,div_neg,div_neg,div_neg] at h
  rw [Cone.rate,sub_neg_eq_add]
  linear_combination L.v * h

theorem height (hg : L.Pole g) :
    1120 * L.left L.b * (2 * L.left L.a - L.left L.r + L.left (-g) + L.right L.h+
      L.right L.z - 2 * L.right L.m - 2 * L.right L.p - 4) + 656 * (L.left L.b) ^ 2 ≤
    400 * (2 * (L.left L.a) ^ 2 - (L.left L.r) ^ 2 + (L.left (-g)) ^ 2+
      (L.right L.m) ^ 2 + 2 * (L.right L.p) ^ 2) := by
  have hd : L.E.natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (L.ok.edge _ _) (L.ok.edge _ _))
  have hp := L.ok.pos false
  have h₂ := L.bu.trans L.uv
  have h₃ := L.uv.trans L.vh
  have he := (neg_neg_of_pos hg.pos).trans L.upos
  refine double L.vpos L.tp L.atU hd (L.ok.widths _) (hp _ L.upos) (hp _ L.vpos)
    (L.lzero ▸ L.rl L.rpos L.rv)
    (L.rl (L.rc.trans L.ca) (L.au.trans L.uv)) (L.rl L.ab h₂) (L.gap L.su)
    (L.lp (he.trans L.uv)) (L.lzero ▸ L.rl (neg_neg_of_pos hg.pos) L.vpos)
    (L.rp L.vm) (L.rp L.vp) (L.rr L.hm L.vh) (L.rp L.vz) (L.rr L.lz L.vl) ?_ ?_
  · exact L.row L.sv L.vh L.vpos hg L.Qend (L.early₂.sign false)
  rw [L.move_left L.au,L.move_left L.bu,L.move_left he,
    L.move_left (L.rc.trans L.cu),L.move_left L.su,L.move_right L.vh,
    L.move_right L.vl,L.move_right L.vm,L.move_right L.vp]
  exact L.row L.su h₃ L.upos hg L.Qzero (L.early.sign false)
end Frame

end
end SPR.N9.Cross

