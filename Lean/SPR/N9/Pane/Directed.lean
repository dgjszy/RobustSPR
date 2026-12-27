import SPR.N9.Pane.Cell
import SPR.N8.Dyadic.Interval

/-!
# Order operations, including cases with unresolved denominators
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic
variable {a b n : ℕ} {x y z : ℝ}

theorem val_le (h : a ≤ unit) : val a ≤ 1 := (vle.mpr h).trans_eq vone
theorem val_lt (h : a < unit) : val a < 1 := (vlt.mpr h).trans_eq vone
theorem val_pos (h : 0 < a) : 0 < val a := vzero.symm.trans_lt (vlt.mpr h)

theorem loPart (h : Lo a x) (k : Hi b y) : Lo (a-b) (max 0 (x-y)) := by
  rcases le_total b a with e | e
  · unfold Lo
    rw [vsub e]
    exact (sub_le_sub h.le k.le).trans (le_max_right _ _)
  rw [Nat.sub_eq_zero_of_le e]
  exact Lo.zero (le_max_left _ _)

theorem hiPart (h : Hi a x) (k : Lo b y) : Hi (a-b) (max 0 (x-y)) :=
  ⟨le_max_left _ _,max_le (nn _) ((sub_le_sub h.le k.le).trans (vsub_ge _ _))⟩

theorem ceiling (h : Hi a x) (k : Lo b y) (hz : 0 ≤ z)
    (hu : z ≤ n) (he : z*y ≤ x) : Hi (Cell.limit n a b) z := by
  have hh : Hi (n*unit) z := ⟨hz,by simpa only [vmul,vone,mul_one] using hu⟩
  unfold Cell.limit
  split
  · exact hh
  · rename_i hh'
    have hb : 0 < b := Nat.pos_of_ne_zero fun e => hh' (beq_iff_eq.mpr e)
    exact hh.best ((h.div k hb).to hz
      ((le_div_iff₀ ((val_pos hb).trans_le k.le)).mpr he))

theorem min_le_of_hi (i : Hi a x) (j : Hi b y) :
    Hi (min a b) (min x y) :=
  (i.to (le_min i.nn j.nn) (min_le_left _ _)).best
    (j.to (le_min i.nn j.nn) (min_le_right _ _))

theorem lowerJoin (i : Lo a x) (j : Lo b y) (hx : x ≤ 1) (hy : y ≤ 1) :
    Lo (Cell.meet a b) (1-(1-x)*(1-y)) :=
  ((i.comp hx).mul (j.comp hy)).comp
    (mul_le_one₀ (sub_le_self _ i.nn) (sub_nonneg.mpr hy) (sub_le_self _ j.nn))

theorem upperJoin (i : Hi a x) (j : Hi b y) (hx : x ≤ 1) (hy : y ≤ 1) :
    Hi (Cell.join a b) (1-(1-x)*(1-y)) :=
  ((i.comp hx).mul (j.comp hy)).comp
    (mul_le_one₀ (sub_le_self _ i.nn) (sub_nonneg.mpr hy) (sub_le_self _ j.nn))


end
end SPR.N9.Pane
