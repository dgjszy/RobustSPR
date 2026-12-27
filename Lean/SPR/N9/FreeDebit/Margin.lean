import SPR.N9.FreeDebit.Pair

/-!
# The available margin after paying the entire late reading
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def shiftLoss := 1 - 1 / C.increase C.v
def earlyLoss := (C.q - C.k) * (C.v - C.i) / ((C.k - C.v) * (C.i - C.z))
def shortRatio := (C.k - C.z) / (C.q - C.z)

theorem kq : C.k < C.q := C.kn.trans (C.nN.trans (C.Nδ.trans C.δq))
theorem zk : C.z < C.k := C.zv.trans C.vk
theorem zq : C.z < C.q := C.zk.trans C.kq
theorem iv : C.i < C.v := C.iK.trans C.Kv

theorem shiftLoss_pos : 0 < C.shiftLoss :=
  sub_pos.mpr ((div_lt_one (one_pos.trans C.increase_gt)).mpr C.increase_gt)

theorem earlyLoss_pos : 0 < C.earlyLoss :=
  div_pos (mul_pos (sub_pos.mpr C.kq) (sub_pos.mpr C.iv))
    (mul_pos (sub_pos.mpr C.vk) (sub_pos.mpr C.zi))

theorem shortRatio_pos : 0 < C.shortRatio :=
  div_pos (sub_pos.mpr C.zk) (sub_pos.mpr C.zq)

theorem lateRisk_eq : 1 - C.lateRisk = C.shortRatio * (1 - C.earlyLoss) := by
  have hi := sub_pos.mpr C.zi
  have hk := sub_pos.mpr C.vk
  have hq := sub_pos.mpr C.zq
  unfold lateRisk shortRatio earlyLoss
  field_simp
  ring

theorem earlyMass_lt : C.earlyMass < 1 :=
  (lt_mul_of_one_lt_right C.earlyMass_pos C.windowFee_gt).trans C.fifth_sixth.2

theorem full_margin :
    C.coreGain * C.fifthShape * C.fifthHeight / C.earlyMass +
      C.windowFee * C.secondFee * C.lateRisk < 1 / C.increase C.v := by
  rw [lt_div_iff₀ (one_pos.trans C.increase_gt)]
  have hh := C.fifth_sixth.1
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem positive_front : 0 < C.coreGain * C.fifthShape * C.fifthHeight :=
  mul_pos (mul_pos C.coreGain_pos (one_pos.trans C.fifthShape_gt)) C.fifthHeight_pos

theorem margin :
    C.coreGain * C.fifthShape * C.fifthHeight / C.earlyMass + C.shiftLoss <
      C.shortRatio * (1 - C.earlyLoss) := by
  rw [← C.lateRisk_eq,shiftLoss]
  have h := lt_mul_of_one_lt_left C.lateRisk_pos
    (one_lt_mul_of_lt_of_le C.windowFee_gt C.secondFee_gt.le)
  linarith only [C.full_margin,h]

theorem first_paid :
    C.coreGain * C.fifthHeight < C.shortRatio * (1 - C.earlyLoss) := by
  have h₁ := mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_right C.coreGain_pos C.fifthShape_gt) C.fifthHeight_pos
  have h₂ := lt_div_iff₀ C.earlyMass_pos |>.mpr
    (mul_lt_of_lt_one_right C.positive_front C.earlyMass_lt)
  exact (h₁.trans h₂).trans ((lt_add_of_pos_right _ C.shiftLoss_pos).trans C.margin)

theorem losses_lt : C.shiftLoss < C.shortRatio * (1 - C.earlyLoss) :=
  (lt_add_of_pos_left _ (div_pos C.positive_front C.earlyMass_pos)).trans C.margin

theorem earlyLoss_lt : C.earlyLoss < 1 :=
  sub_pos.mp (pos_of_mul_pos_right (C.shiftLoss_pos.trans C.losses_lt) C.shortRatio_pos.le)

theorem head_limit : (C.v - C.i) * (C.q - C.v) < (C.k - C.v) * (C.v - C.z) := by
  have he := C.earlyLoss_lt
  rw [earlyLoss,div_lt_one (mul_pos (sub_pos.mpr C.vk) (sub_pos.mpr C.zi))] at he
  linarith only [he]


end SPR.N9.FreePin.Layout
end
