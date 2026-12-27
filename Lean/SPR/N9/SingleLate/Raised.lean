import SPR.N9.SingleLate.Head

/-!
# Simultaneous floors for H and the premium in the true late bill
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {t : Layout} {v : State} {f : Early} {p : Volume} {r : ℕ}

theorem raised_le (u : Laws t) (b : Late p t) (he : val r ≤ t.head) :
    val (raised p r) ≤ t.H := by
  unfold raised
  split
  · exact b.h
  rename_i hn
  have hp := positive.mpr (Nat.pos_of_ne_zero (by simpa using hn : r ≠ 0))
  have h₁ := root_gap u (nn _) (nn _) hp b.j b.m he
  have h₂ := rootH (rounded_delta b hp)
  apply lower_hi b.h
  apply down t.Hp.le
  rw [twice,sum,sum]
  exact (mul_le_mul_of_nonneg_left (mul_lower _ _) (by norm_num : 0 ≤ (2:ℝ))).trans
    (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) t.Hp.le))

theorem premium_lower (hr : val r ≤ t.head) :
    val (divD (4 * rootD r) (sqU (scale + rootD r))) ≤ t.premium := by
  have hh : Real.sqrt t.head ≤ 1 := by simpa using Real.sqrt_le_sqrt (head_one t)
  refine le_trans ?_ (SinglePremium.mono (nn _) (rootL hr) hh)
  have hp := add_pos_of_pos_of_nonneg one_pos (nn (rootD r))
  refine ratio_lower ?_ (sqH (addU unit.ge le_rfl) hp.le) (sq_pos_of_pos hp)
  rw [times]
  norm_num

theorem charges_H (u : Laws t) (a : Fits v t) (h : First f t) (b : Late p t)
    (w : Fourth) : val (charges v f w p).h ≤ t.H :=
  raised_le u b (head_le a h b.h)

theorem charges_premium (u : Laws t) (a : Fits v t) (h : First f t) (b : Late p t)
    (w : Fourth) : val (charges v f w p).premium ≤ t.premium :=
  premium_lower (head_le a h (charges_H u a h b w))

end SPR.N9.SingleLate
end
