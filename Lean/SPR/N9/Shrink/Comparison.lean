import SPR.N9.Shrink.Scalar

/-!
# Moving the two inner positions at fixed product

The gap lower bound and the product inequality force K above the
scale l. Both numerator and denominator then improve in the same direction.
-/

namespace SPR.N9.Shrink

variable {B P U K H l : ℝ}

theorem scale_lt (hp : P < 1) (hu : 0 < U) (hl : 0 < l) (hl' : l < 1)
    (hk : 1 - P + U < K) (hm : P * l ^ 2 < U * K) : l < K := by
  by_contra! he
  have h : U < P*l := by linarith only [he,hk,mul_pos (sub_pos.mpr hp) (sub_pos.mpr hl')]
  linarith only [hm,mul_lt_mul_of_pos_right h hl,mul_le_mul_of_nonneg_left he hu.le]

theorem compare (hb : 0 < B) (hp : B < P) (hp' : P < 1) (hl : 0 < l) (hl' : l < 1)
    (hk : l < K) (hh : K < H) (hm : P * l ^ 2 < U * K) :
    (H-U)*(H-K) < (H-l*B)*(H-l) ∧
    l^2*(2*B*(1+B)) < (B+U)*(B+K) := by
  have ho := hl.trans hk
  have ht := ho.trans hh
  have hd := sub_pos.mpr hk
  have hq := sub_pos.mpr (lt_trans (mul_lt_of_lt_one_left hl hp') hk)
  have he := sub_pos.mpr hm
  constructor
  · apply (mul_lt_mul_iff_right₀ ho).mp
    have h₁ := mul_pos (mul_pos ht hd) hq
    have h₂ := mul_pos (sub_pos.mpr hh) he
    have h₃ := mul_pos (mul_pos (mul_pos ho hl) (sub_pos.mpr hp))
      (sub_pos.mpr (hk.trans hh))
    linarith only [h₁,h₂,h₃]
  · have hg : (B+l*P)*(B+l) < (B+U)*(B+K) := by
      apply (mul_lt_mul_iff_right₀ ho).mp
      linarith only [mul_pos (mul_pos hb hd) hq,mul_pos (add_pos hb ho) he]
    have hw : l*(2*B) < B + l*P := by
      linarith only [mul_pos hl (sub_pos.mpr hp),mul_pos hb (sub_pos.mpr hl')]
    have hy : l*(1+B) < B+l := by linarith only [mul_pos hb (sub_pos.mpr hl')]
    apply lt_trans _ hg
    rw [show l^2*(2*B*(1+B)) = (l*(2*B))*(l*(1+B)) by ring]
    exact (mul_lt_mul_of_pos_right hw (by positivity : 0 < l*(1+B))).trans
      (mul_lt_mul_of_pos_left hy (by have := hb.trans hp; positivity))

end SPR.N9.Shrink

