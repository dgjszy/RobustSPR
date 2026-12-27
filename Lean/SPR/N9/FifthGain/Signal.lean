import SPR.N9.Chord9.Combine

/-!
# Restoring the two high factors in the comparison at the fifth contact

Only one ratio is removed from the five-factor comparison. The remainder
is strictly decreasing up to the fifth row, including the first node at zero.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face) {x y : ℝ}

/-- The part of the free price that is measured at both contacts. -/
def G (t : ℝ) := (t - r M) * (t - s M) / ((t - c M) * (t - e M))

/-- The two high roots and the fourth weak root, with no rescaling. -/
def ψ (t : ℝ) := (h M - t) * (K M - t) / (l M - t)

def signal (t : ℝ) := G M t * ψ M t

/-- Common factor left after moving one ratio to the other side. -/
def commonFee (t : ℝ) :=
  scale M * ((((H M).γ - t) / (N M - t)) * ((w M 6 - t) / (w M 7 - t)) *
    ((H M).δ - t) * (w M 8 - t))

theorem common_decreasing (hxy : x < y) (hy : y ≤ f M) :
    0 < commonFee M y ∧ commonFee M y < commonFee M x := by
  have hg := hy.trans_lt ((fl M).trans (lg M))
  have h₁ := ratio_step hxy hg (gn M)
  have h₂ := ratio_step hxy (hy.trans_lt (M.right 4 6 (by decide) (by decide)))
    (M.wm 6 7 (by decide) (by decide) (by decide))
  have h₃ : 0 < (H M).δ - y ∧ (H M).δ - y < (H M).δ - x :=
    ⟨sub_pos.mpr (hg.trans (H M).gd),sub_lt_sub_left hxy _⟩
  have h₄ : 0 < w M 8 - y ∧ w M 8 - y < w M 8 - x :=
    ⟨sub_pos.mpr (hy.trans_lt (M.right 4 8 (by decide) (by decide))),
      sub_lt_sub_left hxy _⟩
  have ht := chain (chain (chain h₁ h₂) h₃) h₄
  exact ⟨mul_pos (scale_pos M) ht.1,mul_lt_mul_of_pos_left ht.2 (scale_pos M)⟩

theorem restore (t : ℝ) :
    scale M * tail M t = commonFee M t * ((l M - t) / (K M - t)) := by
  simp only [tail,commonFee,l,K,N,mul_assoc,mul_comm,mul_left_comm]

theorem recover (ht : x < l M) :
    value M x = signal M x * ((l M - x) / (K M - x)) := by
  have hl := sub_pos.mpr ht
  have hk := sub_pos.mpr (ht.trans (lk M))
  have he : ψ M x * ((l M - x) / (K M - x)) = h M - x := by
    rw [ψ]
    field_simp
  rw [signal,mul_assoc,he,G,div_mul_eq_mul_div]
  rfl

theorem before : commonFee M (v M) < signal M (v M) := by
  have hl := (vf M).trans (fl M)
  have ht := Chord9.Free.first M
  rw [restore,recover M hl] at ht
  exact lt_of_mul_lt_mul_right ht
    (div_pos (sub_pos.mpr hl) (sub_pos.mpr (hl.trans (lk M)))).le

theorem after : signal M (f M) < commonFee M (f M) := by
  have hl := fl M
  have ht := Chord9.Free.last M
  rw [restore,recover M hl] at ht
  exact lt_of_mul_lt_mul_right ht
    (div_pos (sub_pos.mpr hl) (sub_pos.mpr (hl.trans (lk M)))).le

theorem strict : signal M (f M) < signal M (v M) :=
  (after M).trans ((common_decreasing M (vf M) le_rfl).2.trans (before M))

end SPR.N9.FifthGain
end
