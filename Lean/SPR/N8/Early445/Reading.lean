import SPR.N8.Early445.Room

/-!
# Rate at the actual third point before any endpoint relaxation
-/

namespace SPR.N8.Early445

noncomputable section

open Scale44 Shared44 Projection445 Chord445

variable {G : Geometry} (E : Early G)

def width (w t : ℝ) := w+(1-w)*t

theorem width_pos {w t : ℝ} (hw : 0 < w) (hw' : w < 1) (ht : 0 < t) :
    0 < width w t := add_pos hw (mul_pos (sub_pos.mpr hw') ht)

theorem replace (G : Geometry) : G.rtail G.w G.y ≤ G.rtail G.w G.h := by
  have hu := G.ap
  have hh := G.hp
  have hw := G.wp
  have hy := G.yp
  have hd := G.dp
  unfold Geometry.rtail
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr G.wa) (sub_pos.mpr G.hy)]

theorem tail (G : Geometry) :
    G.rtail G.w G.y = 1+(G.a-G.w)*shift G/width G.w G.t := by
  have ha := G.ap
  have hw := G.wp
  have hd := G.dp
  have hy := G.yp
  have hh := pos G
  have hv := width_pos G.wp G.w1 G.tpos
  rw [← sub_eq_iff_eq_add',eq_div_iff hv.ne']
  unfold shift
  rw [← mul_div_assoc,eq_div_iff hh.ne']
  unfold Geometry.rtail width Geometry.J Geometry.t
  field_simp
  unfold Geometry.a
  ring

theorem head (P : Profile) :
    P.G.rhead P.G.w = (1+P.χ)*(1-P.G.w)/(1-P.G.w+P.r) := by
  have hz := P.G.zp
  have hs := sub_pos.mpr P.G.ws
  unfold Geometry.rhead Profile.χ Profile.r
  rw [show 1-P.G.w+(P.G.s-1) = P.G.s-P.G.w by ring]
  field_simp
  unfold Geometry.a
  ring

theorem read (P : Profile) :
    (1+P.χ)*(1-P.G.w)/(1-P.G.w+P.r) *
      (1+(P.G.a-P.G.w)*shift P.G/width P.G.w P.G.t) ≤ P.G.rate P.G.w := by
  rw [← head,← tail,P.G.rate_eq]
  have hp : 0 < P.G.rhead P.G.w :=
    mul_pos (div_pos (sub_pos.mpr P.G.w1) P.G.zp)
      (div_pos (sub_pos.mpr P.G.as') (sub_pos.mpr P.G.ws))
  exact mul_le_mul_of_nonneg_left (replace P.G) hp.le

end
end SPR.N8.Early445
