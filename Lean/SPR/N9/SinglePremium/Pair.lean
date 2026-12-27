import SPR.N9.OuterOdds.Ratio

/-!
# Keep the last factor of the comparison at h and l

At both readings the true pole β can be moved to x by the same
cross multiplication. The factors at j and ν are kept on both sides.
-/
noncomputable section
namespace SPR.N9.SinglePremium
open OuterOdds HarmonicGap
variable (C : Pole44.Chart)

def atH (t : ℝ) := (t - C.h) / (C.h - C.x)
def atL (t : ℝ) := (C.l - t) / (C.l - C.x)

theorem price : C.headPrice C.h * C.post C.h < C.post C.l := by
  obtain ⟨N,hn⟩ := C.lowerFactor
  apply lt_of_mul_lt_mul_left _ (C.prices_pos (le_refl C.h)).1.le
  exact (C.late_budget hn).trans (mul_lt_mul (decrease C.dx C.xh C.hl)
    (mul_le_of_le_one_left C.last_cost.1.le (C.head_price C.hl.le).2.le)
    (mul_pos (C.head_price C.hl.le).1 C.last_cost.1) (C.prices_pos (le_refl C.h)).1.le)

theorem pair :
    C.headPrice C.h * (atH C C.j * atH C C.ν) < atL C C.j * atL C C.ν := by
  have hp := price C
  rw [Pole44.Chart.post,Pole44.Chart.post,← neg_sub C.j C.h,
    ← neg_sub C.ν C.h,neg_div,neg_div,neg_mul_neg] at hp
  have hh := sub_pos.mpr C.xh
  have hl := sub_pos.mpr (C.xh.trans C.hl)
  have hb := sub_pos.mpr C.βh
  have hu := sub_pos.mpr (C.βh.trans C.hl)
  have hv := div_pos hb hh
  have hd : (C.h - C.β) / (C.h - C.x) < (C.l - C.β) / (C.l - C.x) := by
    rw [div_lt_div_iff₀ hh hl]
    linarith only [mul_pos (sub_pos.mpr C.hl) (sub_pos.mpr C.xβ)]
  have ht := (mul_lt_mul_of_pos_right hp hv).trans
    (mul_lt_mul_of_pos_left hd C.last_cost.1)
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq ht ?_)
  · unfold atH
    field_simp
  · unfold atL
    field_simp

theorem atH_eq {t : ℝ} (ht : C.h < t) :
    atH C t * (1 - gap C t) = gap C t / gap C C.h - 1 := by
  have hh := sub_pos.mpr C.τh
  have hx := sub_pos.mpr C.xh
  have hp := sub_pos.mpr (C.τh.trans ht)
  rw [atH,complement C (C.τh.trans ht),gap,gap]
  field_simp
  ring

theorem atL_eq {t : ℝ} (ht : C.h < t) :
    atL C t * (1 - gap C t) = 1 - gap C t / gap C C.l := by
  have hh := sub_pos.mpr C.τl
  have hx := sub_pos.mpr (C.xh.trans C.hl)
  have hp := sub_pos.mpr (C.τh.trans ht)
  rw [atL,complement C (C.τh.trans ht),gap,gap]
  field_simp
  ring

theorem paid :
    C.headPrice C.h * ((gap C C.j / gap C C.h - 1) * (gap C C.ν / gap C C.h - 1)) <
      (1 - gap C C.j / gap C C.l) * (1 - gap C C.ν / gap C C.l) := by
  rw [← atH_eq C C.hj,← atH_eq C C.hν,← atL_eq C C.hj,← atL_eq C C.hν,
    mul_mul_mul_comm (atH _ _),mul_mul_mul_comm (atL _ _),← mul_assoc]
  exact mul_lt_mul_of_pos_right (pair C) (mul_pos
    (sub_pos.mpr (gap_lt C (C.xh.trans C.hj)))
    (sub_pos.mpr (gap_lt C (C.xh.trans C.hν))))

end SPR.N9.SinglePremium
end
