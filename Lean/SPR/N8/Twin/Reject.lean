import SPR.N8.Twin.Bounds

/-!
# Soundness of the terminal tests

The last alternative uses the presumed failure to obtain a lower bound
on e. No lower bound on e is inserted into the first cover.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

namespace Inside

variable {R : Region} {b : Cell} (h : Inside R b)

include h

theorem no_last (he : 0 < R.e) (ht : 1 < R.price + R.e) :
    second b (improved b) (1 / (1 + 2 * (1 - cost b (improved b)) / (b 1).hi)) = false := by
  have hn := (l1.clip (h.bound (h.tight he))).weaken
    (show max 0 (1-R.price) ≤ R.e from max_le he.le (by linarith only [ht]))
  have hu := (l2.mul hn).div h.sh R.sp
  exact h.second_ok (h.tight he) he
    (h1.div (l1.add hu) (add_pos_of_pos_of_nonneg one_pos hu.nn))

theorem no_price (he : 0 < R.e) (ht : 1 < R.price + R.e) :
    (cost b (improved b) + 2 * (improved b - (b 1).lo * (1 + pl b)) / 5).valid 1 = false := by
  have hh := h.tight he
  have hk := (h2.mul (hh.sub (h.sl.mul (l1.add h.lop)) R.gap.le)).div l5 (by norm_num)
  exact ((h.bound hh).add (hk.weaken R.en (R.deeper he).2.1)).reject l1 ht

theorem no (ht : 1 < R.price + R.e) (extra : Bool) (hh : extra = true ↔ 0 < R.e) (i : ℕ) :
    ok extra i b = false := by
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h1.reject ((l8.mul h.loq).mul h.sl) R.small
  · exact Bool.or_eq_false_iff.mpr
      ⟨h.vh.reject h.lop R.pv,h1.reject (h.vl.add h.loq) R.vl⟩
  · exact h1.reject (h.sl.mul (h.loq.add (h.ul.mul h.vl))) R.area
  · exact h.base.reject h.width R.wide
  · cases extra
    · rfl
    · exact (h.tight (hh.mp rfl)).reject h.width R.wide
  · cases extra
    · have hz : R.e = 0 := le_antisymm (not_lt.mp (fun hp => Bool.false_ne_true (hh.mpr hp))) R.en
      rw [hz,add_zero] at ht
      exact (h.bound h.base).reject l1 ht
    · exact h.no_price (hh.mp rfl) ht
  · cases extra
    · exact h.first_ok
    · have he := hh.mp rfl
      have hp : 0 < 2*R.e/R.s := div_pos (by positivity) R.sp
      have hu : 1/(1+2*R.e/R.s) ≤ 1 :=
        (div_le_one (add_pos one_pos hp)).mpr (le_add_of_nonneg_right hp.le)
      exact h.second_ok (h.tight he) he
        (h1.weaken (div_nonneg zero_le_one (add_pos one_pos hp).le) hu)
  · cases extra
    · rfl
    · exact h.no_last (hh.mp rfl) ht
  · rfl

end Inside

end Test

end
end SPR.N8.Twin
