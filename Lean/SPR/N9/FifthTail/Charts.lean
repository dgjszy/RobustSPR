import SPR.N9.FifthTail.Joint
import SPR.N9.SixValues.Charts
import SPR.N9.TerminalDrop.Physical
import SPR.N9.LinePrice.Joint
import SPR.N9.Single.Bound

/-!
# Testing the fifth derivative at a tail bound in either chart

Both substitutes are expressed in the original variable of the selected
chart. Only differences are compared in the translated variables.
-/
namespace SPR.N9
noncomputable section
open FourValues

/-- Use the later middle mark instead of the weak root in the single chart. -/
theorem Pole44.Chart.fifth_tail (C : Pole44.Chart) (hs : C.row = 6)
    {rev : Bool} (hm : MonicChart C.D rev) :
    (C.minorRows hs).Required C.penult.t C.sevenH.t ∧
    (C.minorRows hs).Required C.penult.t (2*C.D.w 7 - C.fiveH.t) := by
  obtain ⟨N, hn⟩ := C.lowerFactor
  have ht := (Single.bounds C hn).2
  have hg := (C.mγ hs).trans C.γν
  have hv := C.hm
  have hr := (C.minorRows hs).root_q
  change C.D.z false false 3 < C.sevenH.t at hr
  have hi : C.penult.t < C.D.z false true 3 := by
    unfold Pole44.Chart.m Pole44.Chart.ν at hg
    linarith only [hg]
  have hh : (C.minorRows hs).v.t < C.penult.t :=
    ((C.minorRows hs).fifth.right 6 (by decide) (by decide)).trans
      (by unfold Pole44.Chart.h Pole44.Chart.m at hv; linarith only [hv])
  unfold Pole44.Chart.p Pole44.Chart.j Pole44.Chart.y at ht
  exact ⟨(C.minorRows hs).required hm hr.le hh hi,
    (C.minorRows hs).required hm (by linarith only [hr,ht]) hh hi⟩

/-- The two terminal marks force this earlier cutoff in unshifted coordinates. -/
theorem FreePin.Layout.fifth_tail (M : FreePin.Layout)
    {rev : Bool} (hm : MonicChart M.D rev) :
    M.minorRows.Required (M.D.w 6) ((4*M.D.w 7 - M.first.t - M.five.t)/2) := by
  have ht := M.beyond
  have hr := M.minorRows.root_q
  change M.D.z false false 3 < M.sevenH.t at hr
  change M.first.t - M.zero + (M.five.t - M.zero) +
    2 * (M.sevenH.t - M.zero) < 4 * (M.D.w 7 - M.zero) at ht
  exact M.minorRows.required hm (by linarith only [hr,ht])
    (M.minorRows.fifth.right 6 (by decide) (by decide)) M.minorRows.h_root

end
end SPR.N9
