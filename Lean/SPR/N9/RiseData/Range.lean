import SPR.N9.PeakPrice.WeakFourth
import SPR.N9.PeakPrice.Quarter
import SPR.N9.RiseCover.State

/-!
# Scaling a last-word face by its second lower even root

The three coordinates involve only true roots. The first odd displacement
is strictly positive in a full first-loss box, with no genericity
assumption on the initial closed intervals.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

def delta := (e M - η M) / z M
def fraction := (s M - c M) / (z M - c M)
def gain := ((P M + R M) / z M) * V M (P M)

theorem zp : 0 < z M := (E M).ip
theorem ip : 0 < I M := (H M).ip
theorem cz : c M < z M := (cP M).trans (Pz M)
theorem cs : c M < s M := (cP M).trans (Ps M)
theorem fp : 0 < fraction M := div_pos (sub_pos.mpr (cs M)) (sub_pos.mpr (cz M))

theorem delta_small : delta M < P M / z M := by
  apply div_lt_div_of_pos_right _ (zp M)
  exact (sub_lt_self _ ((R_pos M).trans (Rη M))).trans (eP M)

theorem dp : 0 < delta M := div_pos (sub_pos.mpr (ηe M)) (zp M)

theorem fraction_lt (ht : lifted M) : fraction M < e M / z M := by
  rw [fraction,div_lt_div_iff₀ (sub_pos.mpr (cz M)) (zp M)]
  exact low_charge_cap M ht

theorem range (ht : lifted M) :
    RiseCover.Domain (P M / z M) (delta M) (z M / I M) := by
  refine ⟨?_,?_,dp M,delta_small M,div_pos (zp M) (ip M),?_⟩
  · rw [le_div_iff₀ (zp M)]
    linarith only [odd_quarter M ht,eP M]
  · rw [div_lt_iff₀ (zp M)]
    linarith only [upper_quarter M ht]
  rw [div_lt_div_iff₀ (ip M) (add_pos one_pos (dp M)),delta]
  have hz := zp M
  field_simp
  linarith only [odd_cap M,ig M]

theorem even_total : P M / z M + R M / z M < 1 := by
  rw [← add_div,div_lt_one (zp M),add_comm]
  exact total M

theorem IK : I M < K M := M.bands true false false false 1 2 (by decide)

theorem unit_price : 1 < V M 0 := by
  rw [FifthGain.zero]
  exact (E M).valid.p1

end SPR.N9.RiseData
end
