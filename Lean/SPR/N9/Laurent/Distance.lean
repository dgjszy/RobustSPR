import SPR.N9.Laurent.Quadratic

/-!
# Two scale-free distances at the translated origin
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


theorem dist {k : ℝ} (hk : 1 ≤ k) (h : (F.B.m - F.B.y) * F.B.l < k * F.B.y * F.B.m) :
    (F.B.m - F.B.y) * F.A.l < k * F.A.y * F.A.m := by
  change (F.B.m - F.B.y) * (F.B.l + F.I.ρ) < k * (F.B.y + F.I.ρ) * (F.B.m + F.I.ρ)
  have ht := mul_pos F.I.rp F.B.pm'
  linarith only [h,ht,mul_le_mul_of_nonneg_right hk ht.le,
    mul_pos (mul_pos (zero_lt_one.trans_le hk) F.B.ypos) F.I.rp,
    mul_pos (zero_lt_one.trans_le hk) (sq_pos_of_pos F.I.rp),mul_pos F.B.ypos F.I.rp]

theorem dist₁ (hs : F.Slow) :
    (F.B.m - F.B.y) * F.A.l < 5 * F.A.y * F.A.m :=
  F.dist (by norm_num) (F.R.distance hs F.hm)

theorem dist₂ (hs : F.Slow) :
    (F.A.m - F.o) * F.A.l < 5 * F.o ^ 2 := by
  have hh := F.R.secondDistance hs F.hm F.mj
  have ht : F.B.m - F.I.Ω < 5 * F.I.Ω := by
    apply lt_of_mul_lt_mul_right _ F.B.lpos.le
    linarith only [hh,mul_lt_mul_of_pos_left F.I.ol F.I.po]
  change (F.B.m + F.I.ρ - (F.I.Ω + F.I.ρ)) * (F.B.l + F.I.ρ) < 5 * (F.I.Ω + F.I.ρ) ^ 2
  linarith only [hh,mul_lt_mul_of_pos_right ht F.I.rp,mul_pos F.I.po F.I.rp,
    sq_pos_of_pos F.I.rp]

end Frame

end
end SPR.N9.Laurent

