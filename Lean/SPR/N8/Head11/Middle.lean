import SPR.N8.Head11.Signs
import SPR.N8.Head11.Ratios

/-!
# Lower estimate for the residual on the central chord
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View Chord Middle

namespace Bands

variable {K : Box 8} {W : Witness K} {o : Bool} {B : Data} {b : ℝ} (Z : Bands W o B b)

include Z

theorem middle :
    let d := Chord.dist B.u B.v
    B.v / B.u * (d B.c * d B.d * d B.j) *
        (d (W.band o 1 false) * d (W.band o 3 false) * d (W.band o 5 false)) <
      d B.τ ^ 2 * d B.x ^ 2 * d B.y ^ 2 * (B.L.val B.v / B.L.val B.u) := by
  have ht {z : ℝ} (hz : B.c < z) (hd : z < B.d) : B.γ*B.T z < 0 :=
    mul_neg_of_pos_of_neg B.gp (mul_neg_of_pos_of_neg (B.cpos.trans hz)
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hz)
        (sub_pos.mpr hd)) (sub_pos.mpr (hd.trans B.dj))))
  have hu := ht B.cu (B.uv.trans B.vd)
  have hv := ht B.cv B.vd
  have h₁ : B.S B.L B.u < B.γ*B.T B.u*B.H.eval B.u := by
    have hh := B.odd B.u
    simp [Layout.U] at hh
    linarith only [hh,mul_pos_of_neg_of_neg hu B.hu]
  have h₂ : B.γ*B.T B.v*B.H.eval B.v < B.S B.L B.v := by
    have hh := B.odd B.v
    simp [Layout.U] at hh
    linarith only [hh,mul_neg_of_neg_of_pos hv B.hv]
  have h₃ : 0 < B.S B.L B.u := by
    have hh := B.odd B.u
    simp [Layout.U] at hh
    linarith only [hh,mul_neg_of_neg_of_pos hu (B.dw.pos _ B.upos)]
  have hh := Z.hv
  rw [← Z.realized.H] at hh
  have h₄ := mul_pos_of_neg_of_neg hv hh
  dsimp only
  rw [← Z.odd_ratio B.upos B.vpos,← W.ratio_odd,← Z.base_ratio B.upos B.vpos]
  have hs := Z.scale_pos
  have aux (t : ℝ) (ht : 0 < t) :
      t*|(od o (oddAxis W.poly)).eval t| * |(H K o false).eval t| =
        scale W o*|B.γ*B.T t*B.H.eval t| := by
    have ht' := congrArg abs (Z.realized.axis t)
    rw [abs_mul,abs_of_pos ht,mul_assoc,abs_mul,abs_of_pos hs] at ht'
    rw [ht',← Z.realized.H,mul_assoc,← abs_mul]
  unfold ratio
  rw [← mul_div_mul_comm,← mul_div_mul_comm,aux _ B.upos,aux _ B.vpos,
    Z.realized.base,Z.realized.base,abs_of_pos (mul_pos hs h₃),
    abs_of_pos (mul_pos hs (h₄.trans h₂)),mul_div_mul_left _ _ hs.ne',
    mul_div_mul_left _ _ hs.ne',abs_of_pos h₄,abs_of_pos (h₃.trans h₁),
    div_lt_div_iff₀ (h₃.trans h₁) h₃]
  exact (mul_lt_mul_of_pos_right h₂ h₃).trans (mul_lt_mul_of_pos_left h₁ (h₄.trans h₂))

end Bands

end
end SPR.N8.Head11
