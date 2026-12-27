import SPR.N9.FreeLine.Premium
import SPR.N9.FreeNorm.Floor

/-!
# One direction for the change in both rates at the true upper root
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def skew := (V.src.v - V.src.K) / V.src.lateUnit
def ell := V.src.angleRise / V.S
def ep := V.src.capped V.src.p
def ey := V.src.capped V.src.y
def slope := V.src.chord.d * V.S
def g := V.src.yFee * V.S

theorem skew_pos : 0 < V.skew := div_pos (sub_pos.mpr V.src.Kv) V.src.lateUnit_pos
theorem ell_pos : 0 < V.ell := div_pos V.src.angleRise_pos V.sp
theorem ep_pos : 0 < V.ep := V.src.capped_pos V.src.vp.le
theorem ey_pos : 0 < V.ey := V.src.capped_pos V.src.vy.le
theorem ep_le : V.ep ≤ 1 := V.src.capped_le _
theorem ey_le : V.ey ≤ 1 := V.src.capped_le _
theorem g_pos : 0 < V.g := mul_pos V.src.yFee_pos V.sp

theorem skew_eq : V.skew = V.m * V.D / (1 - V.D) := by
  have h := sub_pos.mpr V.src.Kk
  have hv := sub_pos.mpr V.src.vk
  have := V.src.lateUnit_pos
  rw [eq_div_iff (sub_pos.mpr V.Do).ne',skew,m,D,normPt]
  field_simp
  ring

theorem skew_T :
    1 + V.T * (V.b + V.skew) = (V.src.q - V.src.K + V.src.evenGap) / (V.src.q - V.src.v) := by
  have := sub_pos.mpr V.src.vq
  have := V.src.lateUnit_pos
  change 1 + V.src.backPt V.src.q * (V.b + V.skew) = _
  unfold b skew backPt
  field_simp
  ring

theorem skew_S : 1 + V.S * V.skew = (V.src.p - V.src.K) / (V.src.p - V.src.v) := by
  have := sub_pos.mpr V.src.vp
  have := V.src.lateUnit_pos
  change 1 + V.src.backPt V.src.p * V.skew = _
  unfold skew backPt
  field_simp
  ring

theorem ell_eq : V.ell = V.b / ((1 + V.T * (V.b + V.skew)) * (1 + V.S * V.skew)) := by
  have := V.src.lateUnit_pos
  have := sub_pos.mpr V.src.vq
  have := sub_pos.mpr V.src.vp
  have := sub_pos.mpr (V.src.Kv.trans V.src.vp)
  have := add_pos (sub_pos.mpr (V.src.Kv.trans V.src.vq)) V.src.evenGap_pos
  rw [V.skew_T,V.skew_S]
  change V.src.angleRise / V.src.backPt V.src.p = _
  unfold angleRise b backPt
  field_simp

theorem rel_span : V.src.relativeSpan = 1 - V.P := by
  apply mul_right_cancel₀ V.sp.ne'
  rw [sub_mul,one_mul,P,div_mul_cancel₀ _ V.sp.ne']
  exact V.src.relativeSpan_eq

theorem ell_S : V.ell * V.S = V.src.angleRise := div_mul_cancel₀ _ V.sp.ne'

theorem ell_span : V.ell * (V.S - V.T) = V.src.angleRise * V.src.relativeSpan := by
  have he : V.src.relativeSpan * V.S = V.S - V.T := V.src.relativeSpan_eq
  rw [← he,mul_comm V.src.relativeSpan,← mul_assoc,V.ell_S]


end SPR.N9.FreeUnit.Chart
end
