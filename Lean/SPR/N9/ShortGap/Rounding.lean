import SPR.N9.ShortGap.Leaf
import SPR.N8.Horizontal.Points

/-!
# One-sided rounding of the intermediate fractions
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8.Certificate.Grid SPR.N8.Horizontal.Test

theorem roundUp {a : Fr} {x : ℝ} (h : Hi a x) : Hi (up a) x := by
  unfold up
  split
  · exact h
  next he =>
    have hd : 0 < a.d := Nat.pos_of_ne_zero (by simpa using he)
    have hh : a.n * 4294967296 < (a.n * 4294967296 / a.d + 1) * a.d :=
      Nat.lt_div_mul_add hd |>.trans_eq (by ring)
    have hp : (0:ℝ) < a.d := by exact_mod_cast hd
    have hu : (a.n:ℝ) * 4294967296 < ((↑(a.n * 4294967296 / a.d + 1:ℕ)):ℝ) * a.d := by
      exact_mod_cast hh
    refine ⟨h.nn,?_⟩
    change x * (↑(4294967296:ℕ):ℝ) ≤ _
    rw [Nat.cast_ofNat]
    apply le_of_mul_le_mul_right _ hp
    linarith only [h.le,hu]

theorem up_pos {a : Fr} (hd : 0 < (up a).d) : 0 < val (up a) := by
  refine div_pos (Nat.cast_pos.mpr ?_) (Nat.cast_pos.mpr hd)
  unfold up at *
  split at hd
  next he =>
    have : a.d = 0 := by simpa using he
    exact False.elim (hd.ne' this)
  next he =>
    rw [if_neg he]
    exact Nat.succ_pos _
end
end SPR.N9.ShortGap

