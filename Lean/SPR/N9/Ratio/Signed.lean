import SPR.N9.Ratio.Mark

/-!
# Signs of the selected physical readings

The signs use the actual contact height, with the factor t kept in
the weak odd block.
-/

namespace SPR.N9.Mark

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {p : Bool} (a : Mark R r p)

theorem height_sign : Signed p (R.support.row a.i).height := by
  have hi := R.inside a.live
  have he := ((R.support.row a.i).height_pos hi).trans (R.mode.up_iff a.i).symm
  rw [a.dir] at he
  by_cases hp : p = true
  · simpa only [hp] using show Signed true _ from he.mpr hp
  · have h := lt_of_le_of_ne (le_of_not_gt (he.not.mpr hp))
      ((R.support.row a.i).height_ne hi)
    simpa only [Bool.eq_false_iff.mpr hp] using show Signed false _ from h

theorem even_sign (u : Bool) (hu : choice false r = u) :
    Signed (!((!(choice true r)) == p)) ((edge K false u).eval a.x) := by
  have ha : evenAxis (R.support.row a.i).den = edge K false u := by
    rw [R.selected a.live,corner_even,a.cell,hu]
  rw [← ha,x,Realization.t,((R.support.row a.i).physical_data (R.inside a.live)).2.2.2.1]
  have he := ((a.sign true).mul a.height_sign).neg
  simpa only [block,if_true,eval_mul,eval_X,x,Realization.t,neg_mul] using he

theorem odd_sign (v : Bool) (hv : choice true r = v) :
    Signed ((!(choice false r)) == p) ((edge K true v).eval a.x) := by
  have ha : oddAxis (R.support.row a.i).den = edge K true v := by
    rw [R.selected a.live,corner_odd,a.cell,hv]
  rw [← ha,x,Realization.t,((R.support.row a.i).physical_data (R.inside a.live)).2.2.2.2]
  exact (a.sign false).mul a.height_sign

end SPR.N9.Mark

