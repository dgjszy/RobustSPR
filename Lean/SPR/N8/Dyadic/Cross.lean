import SPR.N8.Dyadic.Interval

/-!
# Lower estimates without requiring separation from the zero face
-/

namespace SPR.N8.Dyadic

noncomputable section

variable {a b : ℕ} {x y z : ℝ}

theorem Hi.cut (h : Hi a x) (k : Lo b y) (hz : 0 ≤ z)
    (he : y * (1 - z) ≤ x) : Lo (unit - Dyadic.cap a b) z := by
  by_cases hb : b = 0
  · rw [hb, Dyadic.cap, if_pos (by decide), Nat.sub_self]
    exact Lo.zero hz
  have hp := (vzero.symm.trans_lt (vlt.mpr (Nat.pos_of_ne_zero hb))).trans_le k.le
  exact h.discount k hz (sub_le_comm.mp ((le_div_iff₀ hp).mpr
    ((mul_comm _ _).le.trans he)))

theorem Lo.fourth (h : Lo a (4 * x)) : Lo (quot a (4 * unit)) x := by
  have ht : Hi (4 * unit) 4 := by simpa using Hi.one.times 4
  apply (h.div ht (by norm_num)).to
  exact le_of_eq (by ring)

theorem Lo.square_root (h : Lo a x) : val (root a) ^ 2 ≤ x :=
  (floor_sq a).trans h.le

end
end SPR.N8.Dyadic
