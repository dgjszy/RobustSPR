import SPR.N9.FifthGain.Width

/-!
# The ordinary even width from the second contact to its first upper root

Evaluate the width at R and at an earlier argument t. Because the lower
even block starts at zero it contributes with a negative sign to each
original reading. Using the divided cubic avoids a division by t.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free Polynomial

variable (M : Face) {t : ℝ}

def highEven (t : ℝ) := (E M).μ * (P M - t) * (γ M - t) * (δ M - t)
def lowEven (t : ℝ) := (E M).κ * (z M - t) * (K M - t) * (N M - t)

theorem width_even (t : ℝ) :
    (E M).W.eval t = (R M - t) * highEven M t + t * lowEven M t := by
  rw [(E M).prod]
  have h : (E M).α = 0 := M.z0
  rw [h,sub_zero]
  change (E M).μ * ((t - R M) * (t - P M) * (t - γ M) * (t - δ M)) -
    (E M).κ * (t * (t - z M) * (t - K M) * (t - N M)) = _
  rw [← neg_sub (R M),← neg_sub (P M),← neg_sub (γ M),← neg_sub (δ M),
    ← neg_sub (z M),← neg_sub (K M),← neg_sub (N M)]
  simp only [highEven,lowEven,mul_neg,neg_neg,sub_neg_eq_add,mul_assoc,
    mul_left_comm,mul_comm]

theorem low_step (ht : t < R M) : 0 < lowEven M (R M) ∧ lowEven M (R M) < lowEven M t := by
  have hz := (E M).rs.trans (E M).si
  have hk := hz.trans (E M).ik
  have hn := hk.trans ((E M).kg.trans ((E M).gd.trans (E M).dn))
  have h₁ : 0 < (E M).κ * (z M - R M) ∧
      (E M).κ * (z M - R M) < (E M).κ * (z M - t) :=
    ⟨mul_pos (E M).κp (sub_pos.mpr hz),
      mul_lt_mul_of_pos_left (sub_lt_sub_left ht _) (E M).κp⟩
  exact chain (chain h₁ ⟨sub_pos.mpr hk,sub_lt_sub_left ht _⟩)
    ⟨sub_pos.mpr hn,sub_lt_sub_left ht _⟩

theorem even_charge (h₀ : 0 ≤ t) (ht : t < R M) : highEven M t < lowEven M t := by
  have hd := (E M).deg.trans_lt (by decide : 4 < 5)
  have hw : (E M).W.eval t ≤ (E M).W.eval (R M) := by
    rw [eval_eq_sum_range' hd,eval_eq_sum_range' hd]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ ht.le j) ((E M).nn j)
  rw [width_even,width_even,sub_self,zero_mul,zero_add] at hw
  have hh := mul_lt_mul_of_pos_left (low_step M ht).2 (h₀.trans_lt ht)
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ht).le
  linarith only [hw,hh]

end SPR.N9.FifthGain
end
