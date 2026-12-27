import SPR.N9.FifthGain.Signal

/-!
# Comparing the two upper and lower odd triples

At a nonnegative point below the first lower odd root, the value of
the ordinary odd width is no larger than at that root. Remove the first
factor of each quartic without differentiating.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free Polynomial

variable (M : Face) {t : ℝ}

abbrev p := (H M).π
abbrev g := (H M).γ
abbrev d := (H M).δ

def upper (t : ℝ) := (p M - t) * (g M - t) * (d M - t)
def lower (t : ℝ) := (I M - t) * (k M - t) * (n M - t)

theorem ordinary (h₀ : 0 ≤ t) (ht : t < η M) :
    (H M).W.eval t ≤ (H M).W.eval (η M) := by
  have hd := (H M).deg.trans_lt (by decide : 4 < 5)
  rw [eval_eq_sum_range' hd,eval_eq_sum_range' hd]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ ht.le j) ((H M).nn j)

theorem eval_width (t : ℝ) :
    (H M).W.eval t = (e M - t) * upper M t - (η M - t) * lower M t := by
  rw [(H M).prod]
  have h₁ : (H M).κ = 1 := M.monic false
  have h₂ : (H M).μ = 1 := M.monic true
  rw [h₁,h₂,one_mul,one_mul]
  change (t - e M) * (t - p M) * (t - g M) * (t - d M) -
    (t - η M) * (t - I M) * (t - k M) * (t - n M) = _
  rw [← neg_sub (e M),← neg_sub (p M),← neg_sub (g M),← neg_sub (d M),
    ← neg_sub (η M),← neg_sub (I M),← neg_sub (k M),← neg_sub (n M)]
  simp only [upper,lower,mul_neg,neg_mul,neg_neg,mul_assoc]

theorem up_step (ht : t < η M) : 0 < upper M (η M) ∧ upper M (η M) < upper M t := by
  have hp := (ηe M).trans (H M).rs
  have hg := hp.trans ((H M).si.trans ((H M).ik.trans (H M).kg))
  have hd := hg.trans (H M).gd
  exact chain (chain ⟨sub_pos.mpr hp,sub_lt_sub_left ht _⟩
    ⟨sub_pos.mpr hg,sub_lt_sub_left ht _⟩) ⟨sub_pos.mpr hd,sub_lt_sub_left ht _⟩

theorem triple (h₀ : 0 ≤ t) (ht : t < η M) : upper M t < lower M t := by
  have hw := ordinary M h₀ ht
  rw [eval_width,eval_width,sub_self,zero_mul,sub_zero] at hw
  have hu := mul_lt_mul_of_pos_left (up_step M ht).2 (sub_pos.mpr (ηe M))
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ht).le
  linarith only [hw,hu]

theorem discount (h₀ : 0 ≤ t) (ht : t < η M) :
    (z M - t) * (g M - t) * (d M - t) < lower M t := by
  have hz := (ηe M).trans ((eP M).trans (E M).si)
  have hg := ht.trans (hz.trans ((ig M).trans ((H M).si.trans ((H M).ik.trans (H M).kg))))
  refine lt_trans ?_ (triple M h₀ ht)
  rw [upper]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_right (ig M) _) (sub_pos.mpr hg))
    (sub_pos.mpr (hg.trans (H M).gd))

end SPR.N9.FifthGain
end
