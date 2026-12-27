import SPR.N9.Radial.Inner
import SPR.N9.Radial.Outer
import SPR.N9.Radial.Near
import SPR.N9.Radial.Far
import SPR.N9.Radial.FirstScale

/-!
# Two endpoint tests at the common area floor
-/
namespace SPR.N9.Radial
noncomputable section

open SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone

namespace First

theorem pass (lower small : Bool) : cone (atFloor lower small) small := by
  intro D x t R y hd hx ht hr hy
  have hn := inputs hd hx ht hr hy
  cases lower <;> cases small
  · exact Radix.sound outer (args D x t R y) hn
  · exact Radix.sound inner (args D x t R y) hn
  · exact Radix.sound far (args D x t R y) hn
  · exact Radix.sound near (args D x t R y) hn

/-- The two comparisons use the physical maximum. -/
theorem bound (lower : Bool) {h D i t R j : ℝ} (P : Radius h D i t R j) :
    ∃ A B : ℝ, 0 < B ∧ A / B = max ((h+D+i)^3/(h+D)) ((t+R+j)^2) ∧
      0 ≤ form lower h D i t R j A B := by
  rcases le_total ((t+R+j)^2) ((h+D+i)^3/(h+D)) with hu | hu
  · rw [max_eq_left hu]
    have hi := (le_div_iff₀ P.dp).mp hu
    rw [mul_comm] at hi
    exact ⟨_,_,P.dp,rfl,P.inside (scaling lower true) (pass lower true) hi⟩
  rw [max_eq_right hu]
  have hi := (div_le_iff₀ P.dp).mp hu
  rw [mul_comm _ (h+D)] at hi
  have hh := P.outside (scaling lower false) (pass lower false) hi
  refine ⟨(t+R+j)^2,1,zero_lt_one,div_one _,?_⟩
  simpa only [atFloor,Bool.false_eq_true,if_false,N,Nat.cast_one] using hh

end First

end
end SPR.N9.Radial
