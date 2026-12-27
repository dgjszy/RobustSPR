import SPR.N9.TwinFee.Short
import SPR.N9.RightPair.Together

/-!
# Uniform bound on the cost of the two low Newton coefficients
-/
namespace SPR.N9.TwinFee
noncomputable section

/-- Here d = 1 and h = 1 - (Y - i). -/
def middle (h V L M : ℝ) := ((1 + L) * V + h * L) / (M * h * L)

def low (h V L M i : ℝ) := h * L *
  (middle h V L M + i * RightPair.last 1 h V M (middle h V L M) 0)

variable {h V L M i : ℝ}

theorem low_bound (hh : 0 < h) (hv : 1 ≤ V) (hm : 1 ≤ M) (hl : 0 < L)
    (ht : L + 1 = M + h) (hlm : L ≤ M) (hi : 0 ≤ i) :
    low h V L M i ≤ V * (1 + i) * ((1 + 2 * h) * (1 + h)) := by
  have mp : 0 < M := by linarith
  have vp : 0 < V := by linarith
  have R : h * L * middle h V L M ≤ V * (1 + 2 * h) := by
    rw [middle,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hlv : L ≤ M * V := hlm.trans (le_mul_of_one_le_right mp.le hv)
    have h₀ : h * V ≤ h * (M * V) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left vp.le hm) hh.le
    have hs : (1 + L) * V + h * L ≤ M * V * (1 + 2 * h) := by
      linarith only [congrArg (· * V) ht,h₀,mul_le_mul_of_nonneg_left hlv hh.le]
    linarith only [mul_le_mul_of_nonneg_left hs (mul_pos hh hl).le]
  have hs : V + h + h / V ≤ V * (1 + 2 * h) := by
    have u := div_le_self hh.le hv
    linarith only [u,mul_le_mul_of_nonneg_left hv hh.le]
  have T : h * L * RightPair.last 1 h V M (middle h V L M) 0 ≤
      V * (1 + 2 * h) * (1 + h) := by
    simp only [RightPair.last,add_zero,one_mul,← mul_div_assoc]
    rw [div_le_iff₀ mp,mul_add,← mul_div_assoc]
    have ha : 1 + L ≤ M * (1 + h) := by
      linarith only [ht,mul_le_mul_of_nonneg_left hm hh.le]
    have hp : 0 ≤ V * (1 + 2 * h) := by positivity
    have e : h * L * (V + h + h / V) / h = L * (V + h + h / V) := by field_simp
    rw [e]
    linarith only [R,mul_le_mul_of_nonneg_left hs hl.le,mul_le_mul_of_nonneg_left ha hp]
  rw [low,mul_add]
  linarith only [R,mul_le_mul_of_nonneg_left T hi,
    show 0 ≤ V * (1 + 2 * h) * h by positivity]

end
end SPR.N9.TwinFee
