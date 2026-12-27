import SPR.N9.TwoPrices.Late

/-!
# At the last lower root, compare the exact square with the true-axis envelope
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

def envelope (t : ℝ) :=
  C.W true C.v * (gain C t * grow C C.π t) * (fall C C.y t)^2 * limitQ C t

theorem raw_end (hs : small C C.N) :
    (C.F true).eval C.v * (fall C C.h C.N * fall C C.γ C.N) *
      fall C C.δ C.N * norm C C.N < envelope C C.N := by
  have ht := vN C
  have hr := growing C (rv C) ht
  have hz := growing C (sv C) ht
  have hρ := growing C (ρv C) ht
  have hπ := growing C (πv C) ht
  have hg := gain_pos C ht
  have hl := falling C (C.Nδ.trans (C.δq.trans C.ql)) ht
  have h₀ := C.Wpos true C.zero_v
  have h₁ := mul_lt_mul_of_pos_right (product C ht hs)
    (mul_pos (sq_pos_of_ne_zero (show fall C C.p C.N ≠ 0 from by
      intro h
      have h' := fall_eq C (vp C) C.N
      rw [h,zero_mul] at h'
      exact (sub_pos.mpr C.pN).ne h'))
      (sq_pos_of_pos (falling C (C.Nδ.trans C.δq) ht)))
  have h₂ := mul_lt_mul_of_pos_left (last_pair C)
    (mul_pos (mul_pos (mul_pos hr hz) (mul_pos hρ hπ)) (mul_pos hg hπ))
  have h₃ := mul_lt_mul_of_pos_left (h₁.trans h₂) h₀
  have he := terminal C
  rw [Fprop] at he
  apply lt_of_mul_lt_mul_left _
    (mul_pos (mul_pos (mul_pos hr hz) (mul_pos hρ hπ)) hl).le
  unfold fac frame at he
  unfold envelope
  linarith only [h₃,congrArg (fun z => z * norm C C.N) he]

theorem pair_pos : 0 < fall C C.n C.N * fall C C.γ C.N := by
  have hn := C.ny.trans ((yp C).trans C.pN)
  have hn' : fall C C.n C.N < 0 := by
    apply neg_of_mul_pos_left _ (sub_neg.mpr (vn C)).le
    rw [fall_eq C (vn C)]
    exact sub_pos.mpr hn
  have hg : fall C C.γ C.N < 0 := by
    apply neg_of_mul_pos_left _ (sub_neg.mpr C.vγ).le
    rw [fall_eq C C.vγ]
    exact sub_pos.mpr (C.γn.trans hn)
  exact mul_pos_of_neg_of_neg hn' hg

end Band

end
end SPR.N9.TwoPrices
