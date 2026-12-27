import SPR.N9.Summit.Bill
import SPR.N9.Middle.Pair

/-!
# The upper half from one descent and the four prefix tests
-/
namespace SPR.N9.Summit
noncomputable section

open RatioCost Crest Twin
namespace Scene
variable (U : Scene)

/-- This implication requires no second central comparison. -/
theorem ridge (hh : 1 / 2 < 1 - U.P.H) : (U.data hh).Ridge := by
  refine ⟨hh,(U.tests hh).gain,?_,?_,U.odd_power hh,?_,
    fun w _ hz u => U.projected hh w hz u⟩
  · let P := U.data hh
    have hv : (P.u - P.z) * (P.q - P.u) * P.G < P.u * (P.c - P.u) * P.M P.u := by
      change ((U.data hh).u - _) * (_ - _) * (U.data hh).G < _
      rw [U.G_eq hh,← U.gain hh]
      simp only [P,data,sub_sub_sub_cancel_right]
      exact U.early hh
    exact near P.pp P.pu P.uc P.cq P.zp.le P.zp' P.Gp hv
  · simp only [data,sub_sub_sub_cancel_right,sum]
    exact U.late hh
  rw [Plane.Data.affordable,Plane.Data.limit,add_right_comm (U.data hh).p]
  exact U.full_cost hh

theorem half : 1 / 2 ≤ U.P.H := by
  by_contra! h
  exact (U.ridge (by linarith only [h])).impossible

end Scene
end
end SPR.N9.Summit
