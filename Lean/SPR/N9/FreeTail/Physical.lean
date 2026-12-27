import SPR.N9.FreeTail.Mark

/-!
# The terminal quotients at l and p enter the same margin
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open Twelve.Frame.Fifth

def latePremium (t : ℝ) := (t - C.v) / (t - C.z) * ((C.j - C.z) / (C.j - C.v))

theorem vj : C.v < C.j := C.vd.trans (C.dx.trans C.xj)
theorem jl : C.j < C.l := C.jq.trans C.ql
theorem np : C.n < C.p := C.ny.trans (C.yj.trans C.jp)

theorem premium_identity {t : ℝ} (ht : C.j < t) :
    C.latePremium t = 1 + (t - C.j) * (C.v - C.z) / ((t - C.z) * (C.j - C.v)) := by
  have hj := sub_pos.mpr C.vj
  have hz := sub_pos.mpr (C.zv.trans (C.vj.trans ht))
  unfold latePremium
  field_simp
  ring

theorem premium_gt {t : ℝ} (ht : C.j < t) : 1 < C.latePremium t := by
  rw [C.premium_identity ht]
  exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr C.zv))
    (mul_pos (sub_pos.mpr (C.zv.trans (C.vj.trans ht))) (sub_pos.mpr C.vj)))

theorem marked_both :
    C.latePremium C.l * (C.increase C.v / C.earlyMass*
      (C.coreGain * C.fifthShape * C.fifthHeight)) +
    C.latePremium C.p * C.increase C.v * (C.windowFee * C.secondFee) * C.lateRisk < 1 := by
  obtain ⟨T,ht⟩ := C.obtain_tail
  obtain ⟨L,hv,he⟩ := ht.compare
  have hn := sub_lt_sub_right C.ny C.ω
  have hj := sub_lt_sub_right C.jp C.ω
  have hq := sub_lt_sub_right C.pq C.ω
  have hs := C.tail_ratio ht he
  let F := C.realFifth L
  have hh : F.secondDebit (C.p - C.ω) (C.q - C.ω) < 1 - F.firstDebit :=
    F.portion hv hn hj hq hs
  have hr := (add_lt_add F.mark_five (F.mark_six hn hj hq)).trans
    (lt_sub_iff_add_lt'.mp hh)
  have hss (x y : ℝ) : x - C.ω - (y - C.ω) = x - y := by ring
  have hω : C.v - C.ω- -C.ω = C.v := by ring
  simp only [pairedMark,Twelve.Frame.Fifth.mark,frontCost,shiftFactor,trueGain,trueShape,
    amp,middle,lateWeight,Twelve.Frame.window,Twelve.Frame.mass,Twelve.Frame.latePenalty,
    F,realFifth,moved,hss,hω] at hr
  exact hr

theorem marked_margin :
    C.latePremium C.l * (C.coreGain * C.fifthShape * C.fifthHeight / C.earlyMass) +
    C.latePremium C.p * (C.windowFee * C.secondFee * C.lateRisk) < 1 - C.shiftLoss := by
  rw [shiftLoss,sub_sub_cancel,lt_div_iff₀ (one_pos.trans C.increase_gt)]
  have hh := C.marked_both
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]


end SPR.N9.FreePin.Layout
end
