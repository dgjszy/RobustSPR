import SPR.N9.FreeDebit.Chart
import SPR.N9.FreeDebit.Five
import SPR.N9.FreeDebit.Six

/-!
# Both debits consume a single unit of the same secant
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open Twelve.Frame.Fifth

/-- The shift factor is paid twice at the same v. No change of weak polynomial
or of the physical last roots is made. -/
theorem fifth_sixth :
    C.increase C.v / C.earlyMass * (C.coreGain * C.fifthShape * C.fifthHeight) +
    C.increase C.v * (C.windowFee * C.secondFee) * C.lateRisk < 1 ∧
    C.earlyMass * C.windowFee < 1 := by
  obtain ⟨T,ht⟩ := C.obtain_tail
  obtain ⟨L,hv,he⟩ := ht.compare
  have hn := sub_lt_sub_right C.ny C.ω
  have hj := sub_lt_sub_right C.jp C.ω
  have hq := sub_lt_sub_right C.pq C.ω
  have hs := C.tail_ratio ht he
  let F := C.realFifth L
  have hh : F.secondDebit (C.p - C.ω) (C.q - C.ω) < 1 - F.firstDebit :=
    F.portion hv hn hj hq hs
  have hr := (add_lt_add F.fifth_debit (F.sixth_debit hn hj hq)).trans
    (lt_sub_iff_add_lt'.mp hh)
  have hw := mass_window hv
  have hss (x y : ℝ) : x - C.ω - (y - C.ω) = x - y := by ring
  have hω : C.v - C.ω- -C.ω = C.v := by ring
  simp only [frontCost,shiftFactor,trueGain,trueShape,amp,middle,lateWeight,
    Twelve.Frame.window,Twelve.Frame.mass,Twelve.Frame.latePenalty,F,realFifth,
    moved,hss,hω] at hr hw
  exact ⟨hr,hw⟩

theorem earlyMass_pos : 0 < C.earlyMass :=
  div_pos (mul_pos (sub_pos.mpr C.zr) (sub_pos.mpr (C.zξ.trans C.ξs)))
    (mul_pos (sub_pos.mpr (C.zη.trans (C.ηb.trans C.bc))) (sub_pos.mpr C.zη))

theorem lateRisk_pos : 0 < C.lateRisk := by
  have hk := C.kn.trans (C.nN.trans (C.Nδ.trans C.δq))
  have hv := C.iK.trans C.Kv
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr C.zv) (sub_pos.mpr C.zi))
    (div_pos (sub_pos.mpr (hv.trans C.vk)) (sub_pos.mpr C.vk)))
    (div_pos (sub_pos.mpr hk) (sub_pos.mpr (C.zv.trans (C.vk.trans hk))))

theorem fifthHeight_pos : 0 < C.fifthHeight :=
  div_pos (sub_pos.mpr (C.vk.trans C.kh)) (sub_pos.mpr (C.zv.trans (C.vk.trans C.kh)))

theorem coreGain_pos : 0 < C.coreGain :=
  lt_trans (by norm_num : (0:ℝ) < 866 / 1000) C.core_constant

theorem increase_gt : 1 < C.increase C.v := by
  have h := C.front.mass C.v (C.aη.trans
    (C.ηξ.trans (C.ξπ.trans (C.πi.trans (C.iK.trans C.Kv))))).le
  exact (lt_add_of_pos_right _ (div_pos (sub_pos.mpr C.αz) (sub_pos.mpr C.za))).trans h


end SPR.N9.FreePin.Layout
end
