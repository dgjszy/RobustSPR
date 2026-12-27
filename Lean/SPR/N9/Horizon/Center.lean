import SPR.N9.Crown.First

/-!
# The ordinary widths are inconsistent with the affine cap
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal SPR.N8.Head

noncomputable section

variable {m : ℕ} (L : Layout m)

theorem no_cap (t : Pin L.D 0 true) {p : ℝ[X]} (hp : L.Residual p)
    (hc : value p L.r L.l L.ζ L.c < L.A * ((L.u - L.a) + (L.c - L.b))) : False := by
  apply lengths55 (sub_pos.mpr L.bc) (sub_lt_sub_left L.αb _) (sub_lt_sub_left L.aα _)
    (sub_pos.mpr L.cu) (sub_lt_sub_right L.uv _) (sub_lt_sub_right L.vk _)
    L.small (L.gap t) L.third_gap
  rw [show L.c-L.a+(L.u-L.c) = L.u-L.a by ring]
  have hm := mul_pos (mul_pos (sub_pos.mpr L.rc) (sub_pos.mpr L.cl)) (sub_pos.mpr L.cζ)
  rw [value,div_lt_iff₀ hm] at hc
  have huv := mul_pos (sub_pos.mpr L.cu) (sub_pos.mpr L.cv)
  have he := L.mass55
  rw [hp.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
    ← neg_sub L.u L.c,← neg_sub L.v L.c,neg_mul_neg] at he
  have hh := he.trans (mul_lt_mul_of_pos_left hc (sq_pos_of_pos huv))
  apply (mul_lt_mul_iff_right₀ (mul_pos (mul_pos L.A_pos hm) huv)).mp
  convert hh using 1 <;> ring


end
end SPR.N9.Crown.Layout

