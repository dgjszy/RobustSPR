import SPR.N8.QuarticCost.Check

/-!
# Increasing the first late distance
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

variable {a J j M O z f k t : ℝ}

theorem raiseFc (hb : 1 < f * (1 + M)) (hj : j ≤ J) (hl : 0 < 1 + j + 2 * M - O)
    (hz : 0 < z) (ho : 0 < O) (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c)
    (ht : 0 < Fc a j M O z f k c) : 0 < Fc a J M O z f k c := by
  have hp : 0 < f*(1+M) := zero_lt_one.trans hb
  have hh : 0 < 2*F a j M O z f+k*(2*(1+O)*(f*(1+M)-1)-c*(f*(1+M))) := by
    apply pos_of_mul_pos_left _ hl.le
    unfold Fc at ht
    dsimp only at ht
    linarith only [ht,show 0 ≤ k*O*(c*(f*(1+M))+(1+z)*(1+O)) by positivity]
  have he : F a j M O z f ≤ F a J M O z f := by
    dsimp only [F]
    linarith only [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ 2*(f*(1+M))-1 by linarith),
      mul_nonneg (sub_nonneg.mpr hj) (mul_pos hz (sub_pos.mpr hb)).le]
  dsimp only [Fc] at ht ⊢
  apply ht.trans_le
  gcongr
  all_goals linarith only [hh,hl,he,hj]

theorem raiseJ (hb : 1 < f * (1 + M)) (hj : j ≤ J) (hl : 0 < 1 + j + 2 * M - O)
    (hz : 0 < z) (ho : 0 < O) (hk : 0 < k) (hs : 0 < S M z f)
    (ht : Check a j M O z f k t) : Check a J M O z f k t := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := ht
  have he : F a j M O z f ≤ F a J M O z f := by
    dsimp only [F]
    linarith only [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ 2*(f*(1+M))-1 by linarith),
      mul_nonneg (sub_nonneg.mpr hj) (mul_pos hz (sub_pos.mpr hb)).le]
  refine ⟨h₀.trans_le he,?_,?_,raiseFc hb hj hl hz ho hk (by positivity) h₃,?_,
    raiseFc hb hj hl hz ho hk (by positivity) h₅⟩
  · unfold Fs at *
    linarith only [h₁,mul_nonneg (add_pos zero_lt_one ho).le (sub_nonneg.mpr he),
      mul_nonneg (mul_pos (add_pos zero_lt_one ho) hs).le (sub_nonneg.mpr hj)]
  · unfold Fp at *
    linarith only [h₂,he,mul_nonneg hs.le (sub_nonneg.mpr hj)]
  · unfold Fp at *
    linarith only [h₄,he,mul_nonneg hs.le (sub_nonneg.mpr hj)]

end
end SPR.N8.QuarticCost
