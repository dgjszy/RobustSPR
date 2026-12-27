import SPR.N8.Head11.Bands

/-!
# Reading both chords without dropping the spectral normalization
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View Chord Middle

namespace Bands

variable {K : Box 8} {W : Witness K} {o : Bool} {B : Data} {b : ℝ} (Z : Bands W o B b)

include Z

theorem base_ratio {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let d := Chord.dist u v
    ratio u v (View.spectrum K W.poly o false false) =
      d B.τ ^ 2 * d B.x ^ 2 * d B.y ^ 2 * (B.L.val v / B.L.val u) := by
  have hs := Z.realized.base
  dsimp only
  rw [ratio,hs,hs,abs_mul,abs_mul,mul_div_mul_left _ _ (abs_pos.mpr Z.scale_pos.ne').ne']
  simp only [Layout.S,Layout.R,abs_mul,abs_pow,abs_of_nonneg (B.L.nn hu.le),
    abs_of_nonneg (B.L.nn hv.le),Layout.V,Chord.dist,div_pow,← div_mul_div_comm]
  ring

theorem odd_ratio {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let d := Chord.dist u v
    v / u * ratio u v (od o (oddAxis W.poly)) = v / u * (d B.c * d B.d * d B.j) := by
  have hs := Z.realized.axis
  have hh (t : ℝ) (ht : 0 < t) :
      t*|(od o (oddAxis W.poly)).eval t| = scale W o*B.γ*|B.T t| := by
    simpa [abs_mul,abs_of_pos ht,abs_of_pos Z.scale_pos,abs_of_pos B.gp] using congrArg abs (hs t)
  dsimp only
  rw [ratio,← mul_div_mul_comm,hh _ hv,hh _ hu,
    mul_div_mul_left _ _ (mul_pos Z.scale_pos B.gp).ne']
  simp only [Layout.T,abs_mul,abs_of_pos hu,abs_of_pos hv,Chord.dist,abs_sub_comm B.c,
    abs_sub_comm B.d,abs_sub_comm B.j,← div_mul_div_comm]

end Bands

end
end SPR.N8.Head11
