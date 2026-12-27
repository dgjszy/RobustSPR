import SPR.N9.Short66.Cutoff

/-!
# Applying the early reading at either truncation threshold
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (S : Source G)

def earlyReading (G : Gaps) :=
  G.δ*(1-G.i*G.H) < G.g*(G.V+G.Y)*(1+G.i*G.V)

def limitFee (s : Zone) :=
  allowance s G.ℓ (clipped s G) (budget S) (charge G) G.V

theorem limit_ok (s : Zone) (ht : threshold s ≤ G.H) (he : earlyReading G) :
    S.c ≤ limitFee S s := by
  have hc := clip_pos (G := G) s
  have hv := G.vp
  have hu := free_pos S
  have hl := (level s).1
  have hd : 0 < (clipped s G+G.V)*(1+G.V*(free S)/2) := by positivity
  unfold free at hd
  unfold limitFee allowance
  rw [le_sub_comm,div_le_iff₀ hd]
  rw [show G.ℓ-budget S-S.c = G.g by unfold budget; ring]
  rcases le_total G.Y (threshold s) with hy|hy
  · rw [clipped,min_eq_left hy]
    have h := sub_nonneg.mpr ((div_le_one hl).mpr hy)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h) ((compare_rate S hl ht).trans ?_)
    · have hh := ifree S
      unfold free at hh
      linarith only [mul_lt_mul_of_pos_right hh hl]
    · unfold earlyReading at he
      apply le_trans he.le
      rw [mul_assoc,add_comm G.V G.Y]
      apply mul_le_mul_of_nonneg_left _ G.gp.le
      apply mul_le_mul_of_nonneg_left _ (add_pos G.yp hv).le
      have hh := ifree S
      unfold free at hh
      linarith only [mul_lt_mul_of_pos_right hh hv]
  · rw [clipped,min_eq_right hy,div_self hl.ne',sub_self,zero_mul]
    rw [clipped,min_eq_right hy] at hd
    exact mul_nonneg G.gp.le hd.le

end
end SPR.N9.Short66
