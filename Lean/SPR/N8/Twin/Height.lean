import SPR.N8.Twin.Ceiling

/-!
# The physical source of both lower bounds on W

At the lower odd root z the upper polynomial equals the full width.
Its comparison to the same polynomial at b supplies two factors.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

def H := P.u+P.k-P.b

theorem moment : (P.u - P.b) * (P.k - P.b) < (P.z - P.H) * (P.n - P.z) := by
  have h : (P.i-P.b)*(P.k-P.b) < (P.z-(P.i+P.k-P.b))*(P.n-P.z) := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr P.bz.le)
    have ho := P.oz
    unfold odd at ho
    linarith only [ho]
  have h₁ := mul_pos (sub_pos.mpr P.ui) (sub_pos.mpr (P.bx.trans P.xk))
  have h₂ := mul_pos (sub_pos.mpr P.ui) (sub_pos.mpr P.zn)
  unfold H
  linarith only [h,h₁,h₂]

theorem hz : P.H < P.z := by
  have hp := mul_pos (sub_pos.mpr P.bu) (sub_pos.mpr (P.bx.trans P.xk))
  exact sub_pos.mp (pos_of_mul_pos_left (hp.trans P.moment) (sub_nonneg.mpr P.zn.le))

theorem height : P.H < P.h := P.hz.trans_le P.zh

theorem room : P.H - P.c + 2 * Real.sqrt ((P.u - P.b) * (P.k - P.b)) < P.W := by
  have ha := mul_pos (sub_pos.mpr P.bu) (sub_pos.mpr (P.bx.trans P.xk))
  have hb : 2*Real.sqrt ((P.u-P.b)*(P.k-P.b)) ≤ P.n-P.H := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr (P.hz.trans P.zn).le)
    rw [mul_pow,Real.sq_sqrt ha.le]
    linarith only [P.moment,sq_nonneg ((P.z-P.H)-(P.n-P.z))]
  linarith only [hb,P.WN]

theorem boost : (P.u - P.b) * (P.k - P.b) < (P.h - P.H) * (P.W - (P.H - P.c)) :=
  P.moment.trans_le (mul_le_mul (sub_le_sub_right P.zh _)
    (by linarith only [P.hz,P.WN]) (sub_nonneg.mpr P.zn.le) (sub_nonneg.mpr P.height.le))

end Data

end
end SPR.N8.Twin
