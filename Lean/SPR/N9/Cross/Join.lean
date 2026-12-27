import SPR.N9.Cross.Seat
import SPR.N9.Cross.Mirrors

/-!
# Combining the reciprocal readings without a condition at either endpoint
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

variable {o g : ℝ}

theorem read_forward (hg : L.Pole g) (s : L.Seat o) :
    Half.Reads (L.read hg s) (L.flip.read (L.inverse hg) (L.swap s)) where
  eq := Mirror.axis (L.vpos.trans L.vx) L.vpos L.vx.ne
  product := Mirror.pole L.vpos L.vx hg.pos
  center := Mirror.center L.vpos L.vh L.hx
  point := Mirror.center L.vpos (L.vd.trans s.d) (s.h.trans L.hx)
  lo := Mirror.transfer L.rpos L.rv L.vx
  pa := Mirror.transfer L.low.pos (L.au.trans L.uv) L.vx
  mb := Mirror.transfer L.high.pos (L.bu.trans L.uv) L.vx

theorem read_back (hg : L.Pole g) (s : L.Seat o) :
    Half.Reads (L.flip.read (L.inverse hg) (L.swap s)) (L.read hg s) := by
  have h := L.read_forward hg s
  refine ⟨h.eq.symm,?_,?_,?_,?_,?_,?_⟩
  · rw [h.eq,mul_comm]
    exact h.product
  · rw [h.eq,mul_comm]
    exact Mirror.center L.vpos L.vd (L.dh.trans L.hx)
  · rw [h.eq,mul_comm]
    exact h.point
  · have hv := Mirror.transfer L.flip.rpos L.flip.rv L.flip.vx
    change L.v⁻¹⁻¹ / (L.z⁻¹⁻¹ - L.v⁻¹⁻¹) = _ at hv
    change L.v / (L.z - L.v) = _
    simpa only [inv_inv] using! hv
  · have hv := Mirror.transfer L.flip.low.pos (L.flip.au.trans L.flip.uv) L.flip.vx
    change L.v⁻¹⁻¹ / (L.p⁻¹⁻¹ - L.v⁻¹⁻¹) = _ at hv
    change L.v / (L.p - L.v) = _
    simpa only [inv_inv] using! hv
  · have hv := Mirror.transfer L.flip.high.pos (L.flip.bu.trans L.flip.uv) L.flip.vx
    change L.v⁻¹⁻¹ / (L.m⁻¹⁻¹ - L.v⁻¹⁻¹) = _ at hv
    change L.v / (L.m - L.v) = _
    simpa only [inv_inv] using! hv

include L in
theorem exclude : False := by
  obtain ⟨g,hg⟩ := L.k_form
  obtain ⟨o,ho⟩ := L.choose
  exact Half.impossible (L.read_forward hg ho) (L.read_back hg ho)
end Frame

end
end SPR.N9.Cross

