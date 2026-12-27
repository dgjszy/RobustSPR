import SPR.N8.Envelope.Pair
import SPR.N8.Envelope.Corner

/-!
# The unconditional slope at the upper even endpoint
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

/-- Both alternatives of (250) hold for the same enlargement. -/
theorem signSlope : 1 + S.m * (1 / S.c) < S.Xprice / S.V := by
  rcases lt_or_ge ((S.n + 1) * S.D) 1 with hd|hd
  · rcases lt_or_ge S.c 1 with hc|hc
    · exact h.smallSlope hd hc
    · exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
        (h.strongSign hd hc) h.mp.le) _) (h.strongSlope hd hc)
  · exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
      (h.big hd) h.mp.le) _) h.scaledSlope

/-- Any slope in the indicated price interval satisfies (240) after
rescaling. Its lower endpoint already gives the strict crossing sign. -/
def Offered (S : Scene) (y : ℝ) :=
  1 / S.c ≤ y ∧ 1 + S.m * y ≤ S.Xprice / S.V

theorem base : Offered S (1 / S.c) := ⟨le_rfl, h.signSlope.le⟩

theorem best : Offered S (max (1 / S.c) S.X) := by
  refine ⟨le_max_left _ _, ?_⟩
  rcases le_total (1 / S.c) S.X with hx|hx
  · rw [max_eq_right hx]
    exact h.scaledSlope.le
  · rw [max_eq_left hx]
    exact h.signSlope.le

theorem direct (hd : 1 ≤ (S.n + 1) * S.D) : Offered S S.X :=
  ⟨h.big hd, h.scaledSlope.le⟩

theorem improved (hd : (S.n + 1) * S.D < 1) (hc : 1 ≤ S.c) : Offered S (strong S) :=
  ⟨h.strongSign hd hc, (h.strongSlope hd hc).le⟩

theorem sign {y L : ℝ} (hy : Offered S y) (hl : S.D < L) : 1 < y * (S.z + L) := by
  have hp := h.cp
  have hx := (one_div_pos.mpr hp).trans_le hy.1
  refine lt_of_le_of_lt ((div_le_iff₀ hp).mp hy.1) ?_
  exact mul_lt_mul_of_pos_left (add_lt_add_right hl _) hx

end Scene.Valid

end
end SPR.N8.Envelope
