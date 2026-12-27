import SPR.N9.Short66.Bound

/-!
# Preserving the harmonic bound at the truncated contact
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (S : Source G)

def clipped (s : Zone) (G : Gaps) := min G.Y (threshold s)

theorem level (s : Zone) : 0 < threshold s ∧ threshold s < 1 ∧ 5 ≤ 7*threshold s := by
  cases s <;> norm_num [threshold,rank]

theorem clip_pos (s : Zone) : 0 < clipped s G := lt_min G.yp (level s).1
theorem clip_Y (s : Zone) : clipped s G ≤ G.Y := min_le_left _ _
theorem clip_level (s : Zone) : clipped s G ≤ threshold s := min_le_right _ _

include S

theorem largeY : G.H < 2*G.Y := by
  linarith only [S.harmony,mul_pos G.hp (mul_pos G.lp G.yp)]

theorem clip_lower (s : Zone) (ht : threshold s ≤ G.H) :
    5/(2*rank s-5*G.ℓ) ≤ clipped s G := by
  have hm : (5:ℝ) < rank s := by cases s <;> norm_num [rank]
  have h : (0 : ℝ) < rank s := by linarith only [hm]
  have hk : 0 < 2*rank s-5*G.ℓ := by linarith only [hm,G.l1]
  rw [threshold,div_le_iff₀ h] at ht
  apply le_min
  · rw [div_le_iff₀ hk]
    have hp := add_pos one_pos (mul_pos G.lp G.yp)
    linarith only [mul_le_mul_of_nonneg_right ht hp.le,mul_lt_mul_of_pos_right S.harmony h]
  · rw [threshold,div_le_div_iff₀ hk h]
    linarith only [hm,G.l1]

theorem compare_rate {t : ℝ} (ht : 0 < t) (th : t ≤ G.H) :
    (1-G.Y/t)*(1-G.i*t) ≤ G.δ*(1-G.i*G.H) := by
  have hi : 2*G.i < 1 := (ifree S).trans (free_lt S)
  have ht₁ : G.i*t < 1/2 := by
    linarith only [mul_lt_of_lt_one_right G.ip (th.trans_lt G.h1),hi]
  have h : G.i*t*G.H ≤ G.Y := by
    linarith only [mul_lt_mul_of_pos_right ht₁ G.hp,largeY S]
  have := G.hp
  rw [δ]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr th) (sub_nonneg.mpr h)]

end
end SPR.N9.Short66
