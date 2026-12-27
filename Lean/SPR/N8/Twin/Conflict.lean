import SPR.N8.Twin.Touch
import SPR.N8.Twin.RatiosAt

/-!
# Incompatibility of the two logarithmic derivatives
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Neighbour

variable {S Q : ℝ[X]} {P : Data S Q} (F : Neighbour P)

theorem product_eq {x u v m : ℝ} (hu : u < x) (hv : v < x) :
    part x m u * part x m v * (gap x u * gap x v) = 1 / ((u - m) * (v - m)) := by
  rw [mul_mul_mul_comm,times hu,times hv,← mul_div_mul_comm,one_mul]

theorem normalized_change :
    F.near P.u - F.near P.v ≤
      (P.v - P.u) * (2 * part P.x F.L.m P.u * part P.x F.L.m P.v+
        3 * part P.x P.r P.u * part P.x P.r P.v) * (gap P.x P.u * gap P.x P.v) := by
  apply F.change_near.trans_eq
  rw [mul_assoc (P.v-P.u),add_mul,mul_assoc 2,mul_assoc 3,mul_assoc 2,
    mul_assoc 3,product_eq (P.uv.trans P.vx) P.vx,product_eq (P.uv.trans P.vx) P.vx]
  ring

theorem oppose {i j : ℝ} (hi : i < 1) (hj : j < 1)
    (ha : F.near P.u ≤ i * gap P.x P.u) (hb : F.near P.v ≤ j * gap P.x P.v)
    (hh : 2 * part P.x F.L.m P.u * part P.x F.L.m P.v + 3 * part P.x P.r P.u * part P.x P.r P.v <
      2 - 2 * (i + j) + i * j) : False := by
  have ht := crossing P.uv P.vs P.sx (F.remote_pos ((P.uv.trans P.vx).trans P.xy) P.up)
    (F.remote_pos (P.vx.trans P.xy) P.vp) hi hj F.remote_change ha hb
    (F.touch P.ru P.us P.ue) (F.touch P.rv P.vs P.ve)
  have hp := mul_pos (gap_pos (P.uv.trans P.vx)) (gap_pos P.vx)
  exact (ht.trans_le F.normalized_change).not_ge
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.le (sub_nonneg.mpr P.uv.le)) hp.le)

include F in
/-- The terminal centre, the two gaps and the four tangencies cannot coexist. -/
theorem conflict : False := by
  have hx := sub_pos.mpr (P.uv.trans P.vx)
  have hy := sub_pos.mpr P.vx
  have hp := div_pos hx (sub_pos.mpr F.earlier)
  have hq := div_pos hy (sub_pos.mpr (F.earlier.trans P.uv))
  have hr := div_pos hx (sub_pos.mpr P.ru)
  have ht := div_pos hy (sub_pos.mpr P.rv)
  obtain ⟨ha,hb⟩ := F.costs
  unfold part at ha hb
  obtain ⟨hu,hv⟩ := residual hp hq hr ht ha hb
  rcases le_or_gt 0 F.L.m with hm|hm
  · exact F.oppose (by unfold part; linarith only [ha,hq,hr])
      (by unfold part; linarith only [ha,hp,ht])
      (F.bound le_rfl (P.uv.trans P.vx) hm) (F.bound P.uv.le P.vx hm) hu
  · exact F.oppose (by unfold part; linarith only [ha,hq])
      (by unfold part; linarith only [ha,hp])
      (F.negative le_rfl (P.uv.trans P.vx) hm) (F.negative P.uv.le P.vx hm) hv

end Neighbour

end
end SPR.N8.Twin
