import SPR.N8.Dyadic.Scalar

/-!
# Reusable comparison rules on closed endpoints
-/

namespace SPR.N8.Dyadic

noncomputable section

variable {a b : ℕ} {x y z : ℝ}

/-- A vanishing computed denominator may be handled using the
existing unit bound even when the displayed fraction is 0/0. -/
theorem Hi.cross (h : Hi a x) (k : Lo b y) (hz : 0 ≤ z)
    (hu : z ≤ 1) (he : z * y ≤ x) : Hi (Dyadic.cap a b) z := by
  by_cases hb : b = 0
  · rw [hb, Dyadic.cap, if_pos (by decide)]
    exact Hi.one.to hz hu
  have hp := (vzero.symm.trans_lt (vlt.mpr (Nat.pos_of_ne_zero hb))).trans_le k.le
  exact h.ratio k hz hu ((le_div_iff₀ hp).mpr he)

theorem Hi.trim (h : Hi a x) (hu : x ≤ 1) : Hi (min a unit) x :=
  h.best (Hi.one.to h.nn hu)

theorem oneMinus (a : ℕ) : val (unit - a) ≤ 1 := (vle.mpr (Nat.sub_le _ _)).trans_eq vone
theorem atMost (a : ℕ) : val (min a unit) ≤ 1 := (vle.mpr (min_le_right _ _)).trans_eq vone

theorem Lo.min (h : Lo a x) (k : Lo b y) : Lo (Min.min a b) (Min.min x y) :=
  le_min (h.drop (min_le_left _ _)).le (k.drop (min_le_right _ _)).le

theorem Lo.comp (h : Lo a x) (he : x ≤ 1) : Hi (unit - a) (1 - x) := Hi.compl h he
theorem Hi.comp (h : Hi a x) (he : x ≤ 1) : Lo (unit - a) (1 - x) := Lo.compl h he

end
end SPR.N8.Dyadic
