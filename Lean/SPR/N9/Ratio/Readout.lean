import SPR.N9.Ratio.Physical

/-!
# Two contacts on one corner

The ratio of the two blocks follows from the two original equalities.
The growth of a neighbouring spectrum is the sum of the growth of its
changed block and that of the corresponding ordinary coefficient width.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss Bands Ratio

namespace Ratio

theorem change_abs (a b : ℝ) : changeLog |a| |b| = changeLog a b := by
  simp only [changeLog,Real.log_abs]

theorem change_value {p q : ℝ[X]} {x y : ℝ}
    (hx : p.eval x = -q.eval x) (hy : p.eval y = -q.eval y) :
    growth x y p = growth x y q := by
  rw [growth,hx,hy,change_neg,growth]

/-- Switch one coordinate of the selected corner. -/
noncomputable def neighbor (K : Box 9) (b : ℝ[X]) (odd u v : Bool) :=
  if odd then face K b false u (!v) else face K b false (!u) v

end Ratio

namespace Mark

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {p q : Bool} (a : Mark R r p)

theorem balance_row (u v : Bool) (hu : choice false r = u) (hv : choice true r = v) :
    (block b false * edge K false u).eval a.x =
      -(block b true * edge K true v).eval a.x := by
  have h := a.zero u v hu hv
  rw [face,eval_add] at h
  exact eq_neg_of_add_eq_zero_left h

theorem balance (z : Mark R r q) (u v : Bool) (hu : choice false r = u)
    (hv : choice true r = v) :
    growth a.x z.x (block b false) + growth a.x z.x (edge K false u) =
      growth a.x z.x (block b true) + growth a.x z.x (edge K true v) := by
  have he := change_value (a.balance_row u v hu hv) (z.balance_row u v hu hv)
  rwa [growth_mul (a.sign false).ne (z.sign false).ne (a.ne false u hu) (z.ne false u hu),
    growth_mul (a.sign true).ne (z.sign true).ne (a.ne true v hv) (z.ne true v hv)] at he

theorem neighboring (odd u v : Bool) (hu : choice false r = u)
    (hv : choice true r = v) :
    (neighbor K b odd u v).eval a.x =
      |(block b odd).eval a.x| * (width K odd).eval a.x := by
  have hz := a.zero u v hu hv
  have hs := a.sign odd
  cases odd
  · rw [hu] at hs
    cases u
    · rw [abs_of_pos (show 0 < _ from hs)]
      simp only [neighbor,face,width,eval_add,eval_mul,eval_sub,Bool.not_false,
        Bool.false_eq_true,if_false] at hz ⊢
      linarith
    · rw [abs_of_neg (show _ < 0 from hs)]
      simp only [neighbor,face,width,eval_add,eval_mul,eval_sub,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,if_false] at hz ⊢
      linarith
  · rw [hv] at hs
    cases v
    · rw [abs_of_pos (show 0 < _ from hs)]
      simp only [neighbor,face,width,eval_add,eval_mul,eval_sub,Bool.not_false,if_true] at hz ⊢
      linarith
    · rw [abs_of_neg (show _ < 0 from hs)]
      simp only [neighbor,face,width,eval_add,eval_mul,eval_sub,Bool.not_true,Bool.not_false,
        if_true] at hz ⊢
      linarith

theorem neighbor_pos (odd u v : Bool) (hu : choice false r = u)
    (hv : choice true r = v) : 0 < (neighbor K b odd u v).eval a.x := by
  rw [a.neighboring odd u v hu hv]
  exact mul_pos (abs_pos.mpr (a.sign odd).ne) (width_pos R.ref odd a.pos)

theorem neighbor_growth (z : Mark R r q) (odd u v : Bool) (hu : choice false r = u)
    (hv : choice true r = v) :
    growth a.x z.x (neighbor K b odd u v) = growth a.x z.x (block b odd) +
      growth a.x z.x (width K odd) := by
  rw [growth,a.neighboring odd u v hu hv,z.neighboring odd u v hu hv,
    change_mul (abs_pos.mpr (a.sign odd).ne).ne' (abs_pos.mpr (z.sign odd).ne).ne'
      (width_pos R.ref odd a.pos).ne' (width_pos R.ref odd z.pos).ne',change_abs]
  rfl

end Mark
end SPR.N9

