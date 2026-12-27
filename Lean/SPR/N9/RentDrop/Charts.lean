import SPR.N9.RentDrop.Bound
import SPR.N9.TerminalDrop.Physical
import SPR.N9.Single.Bound

/-!
# The fifth point in the same comparison for both families

The two cutoffs for the last true root are different. In the free
layout we need the early root sum to use the cutoff at a.
-/
namespace SPR.N9
noncomputable section
open SPR.N8

namespace Twelve.Frame
variable (D : Frame)

theorem mark_budget (hg : 0 < D.pairGap) : D.a + D.b < D.τ + D.x := by
  unfold pairGap at hg
  linarith only [hg,D.ατ,D.aρ,D.bc,D.cπ,D.id',D.dx]

theorem final_pair (hg : 0 < D.pairGap) (he : D.τ + D.x + 2 * D.δ < 4 * D.j) :
    D.δ + D.a < 2 * D.j := by
  linarith only [he,D.mark_budget hg,D.ab']

end Twelve.Frame

theorem Pole44.Chart.actual_drop (C : Pole44.Chart) (hs : C.row = 6)
    {L : Twin.Pair} (hv : (C.capture hs L).Live) :
    (C.capture hs L).Charged C.v := by
  obtain ⟨N, hn⟩ := C.lowerFactor
  have hh := (Single.bounds C hn).2
  apply hv.charge_at (C.single_matches hs L) (C.iu.trans C.uv) C.vd
  change C.δ + C.a < 2 * C.j
  linarith only [hh,C.δp,C.ab,C.bc,C.cd,C.dx,C.xy]

theorem FreePin.Layout.actual_drop (M : FreePin.Layout) {L : Twin.Pair}
    (hv : (M.moved L).Live) : (M.moved L).Charged (M.v - M.ω) := by
  have hm := M.free_matches L
  apply hv.charge_at hm (sub_lt_sub_right (M.iK.trans M.Kv) _) (sub_lt_sub_right M.vd _)
  apply (M.moved L).final_pair hm.split.1
  change M.z - M.ω + (M.x - M.ω) + 2 * (M.δ - M.ω) < 4 * (M.j - M.ω)
  linarith only [M.beyond,M.δq]

end
end SPR.N9
