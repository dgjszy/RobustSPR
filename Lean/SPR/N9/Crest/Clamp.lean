import SPR.N9.Crest.Push

/-!
# Lower the shifted root to its provisional nonnegative distance
-/
namespace SPR.N9.Crest
noncomputable section

namespace Descent
variable (P : Descent)

theorem lower {z : ℝ} (hz : 0 ≤ z) (hl : z ≤ P.s) :
    fee P.a P.k P.μ P.h * ((P.c + P.h) * (z + P.b)) <
    fee P.a P.k P.μ P.b * ((P.c + P.b) * (z + P.h)) := by
  have he := fee_pos P.kp P.k1 P.m1.le P.ap (P.at'.trans P.tb) (P.bh.trans P.h1)
  have hx := mul_pos he (add_pos P.cp P.bp)
  apply lt_of_mul_lt_mul_right _ (add_pos_of_nonneg_of_pos P.sz P.bp).le
  linarith only [mul_lt_mul_of_pos_right P.pushed (add_pos_of_nonneg_of_pos hz P.bp),
    mul_nonneg hx.le (mul_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr P.bh).le)]

end Descent
end
end SPR.N9.Crest
