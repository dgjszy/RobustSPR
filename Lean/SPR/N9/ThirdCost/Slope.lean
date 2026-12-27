import SPR.N9.ThirdCost.Cap

/-!
# A strict upper bound for the loss between the second and third roots
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem saved :
    gap M.d M.L + gap M.a M.d + gap M.i M.g + gap M.a M.W <
    gap M.a M.L + gap M.a M.g + gap M.i M.d + gap M.p M.W := by
  have hz := shorter (M.ad.trans M.dp) (M.pq.trans (M.qn.trans M.nz))
  linarith only [M.credit_pos,M.cap,M.far_saving,M.slow,M.rebate,hz,later M.ai M.iA]

/-- Complement of the normalized second-root ratio. -/
def loss := (M.g-M.a)*(M.d-M.i)/((M.d-M.a)*(M.g-M.i))

theorem loss_pos : 0 < M.loss :=
  div_pos (mul_pos (sub_pos.mpr M.ag) (sub_pos.mpr M.id'))
    (mul_pos (sub_pos.mpr M.ad) (sub_pos.mpr M.ig))

theorem loss_eq :
    M.loss*((M.d-M.a)*(M.g-M.i)) = (M.g-M.a)*(M.d-M.i) :=
  div_mul_cancel₀ _ (mul_pos (sub_pos.mpr M.ad) (sub_pos.mpr M.ig)).ne'

theorem loss_bound :
    (M.L-M.d)*(M.W-M.a) < M.loss*(M.L-M.a)*(M.W-M.p) := by
  have hl := sub_pos.mpr (M.ag.trans M.gL)
  have hw := sub_pos.mpr (M.pq.trans (M.qn.trans M.nW))
  have hh := mul_pos (sub_pos.mpr M.ad) (sub_pos.mpr M.ig)
  have hk := (((Tag.up (M.dg.trans M.gL)).mul (Tag.up M.ad)).mul (Tag.up M.ig)).mul
    (Tag.up M.aW)
  have ht := (((Tag.up (M.ag.trans M.gL)).mul (Tag.up M.ag)).mul (Tag.up M.id')).mul
    (Tag.up (M.pq.trans (M.qn.trans M.nW)))
  have he := M.saved
  rw [← hk.value,← ht.value] at he
  have hs := lt_of_not_ge fun h ↦ he.not_ge (Real.log_le_log
    (mul_pos (mul_pos (mul_pos hl (sub_pos.mpr M.ag)) (sub_pos.mpr M.id')) hw) h)
  apply lt_of_mul_lt_mul_right _ hh.le
  calc
    _ = (M.L-M.d)*(M.d-M.a)*(M.g-M.i)*(M.W-M.a) := by ac_rfl
    _ < _ := hs
    _ = _ := by
      linear_combination -(M.L-M.a)*(M.W-M.p)*M.loss_eq

end
end SPR.N9.LastSeven.Face
