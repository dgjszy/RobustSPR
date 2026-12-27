import SPR.N9.Spaced.Weights

/-!
# The lower contact pays for the extra constant term
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)


theorem divided :
    (B.u - I.β) * ((B.y - B.v) + (B.x - B.v) + (B.v - B.u))+
      (1 - I.ζ) * (B.v ^ 2 + B.u * B.v + B.u ^ 2) ≤ (B.y - B.v) * (B.x - B.v) + I.fee := by
  have hu := atU I
  have hv := I.atV
  have e (t : ℝ) := eval_eq_sum_range' (x := t) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)
  rw [e] at hu hv
  norm_num [Finset.sum_range_succ,bottom I,top I] at hu hv
  have a (i j : ℕ) := mul_nonneg (B.dw.coeff j)
    (sub_nonneg.mpr (pow_le_pow_left₀ B.upos.le B.uv.le i))
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos I.wp B.upos)
    B.vpos) (sub_pos.mpr B.uv))
  linarith only [mul_nonneg (mul_pos B.upos B.vpos).le (a 1 2),
    mul_nonneg (mul_pos B.upos B.vpos).le (a 2 3),
    congrArg (fun x => B.v * x) hu,congrArg (fun x => B.u * x) hv]

theorem proportion (hs : B.y - B.v < B.u) :
    (1 - I.ζ) * (B.v ^ 2 + B.u * B.v + B.u ^ 2) ≤ (B.y - B.v) * (B.x - B.v) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (show B.y - B.u ≤ B.v by linarith only [hs]) (sub_pos.mpr (B.uv.trans B.vx)).le
  have h₂ := mul_nonneg B.vpos.le (sub_pos.mpr B.vy).le
  have hw : I.fee ≤ (B.u - I.β) * ((B.y - B.v) + (B.x - B.v) + (B.v - B.u)) := by
    apply le_of_mul_le_mul_right _ B.vpos
    linarith only [firstCost I,mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr I.bu).le,
      mul_nonneg (sub_pos.mpr I.bu).le h₂]
  linarith only [divided I,hw]

end
end SPR.N9.Spaced

