import SPR.N8.Projection445.Second

/-!
# Monotone transfer between the two early contacts
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44


open Shared44.Shape

/-- Ratio of the two pairs of late factors. -/
def reserveRatio (G : Geometry) (t : ℝ) :=
  ((1 + t * G.K) * (1 + t * G.N)) / ((1 + t * G.h) * (1 + t * G.l))

theorem pair_mono {a b x y : ℝ} (hb : 0 < b) (ha : b < a) (hx : 0 < x) (hy : x ≤ y) :
    (1 + b * y) / (1 + b * x) ≤ (1 + a * y) / (1 + a * x) := by
  have hp := hb.trans ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hy)]

theorem reserve_mono (G : Geometry) : φ G ≤ reserveRatio G G.a := by
  rw [φ, reserveRatio, ← div_mul_div_comm, ← div_mul_div_comm]
  exact mul_le_mul (pair_mono G.bp G.ba G.hp (G.hy.trans G.yK).le)
    (pair_mono G.bp G.ba G.lp G.lN)
    (div_nonneg (add_pos zero_lt_one (mul_pos G.bp G.Np)).le
      (add_pos zero_lt_one (mul_pos G.bp G.lp)).le)
    (div_nonneg (add_pos zero_lt_one (mul_pos G.ap G.Kp)).le
      (add_pos zero_lt_one (mul_pos G.ap G.hp)).le)

namespace Profile

variable (P : Profile)

/-- First contact equation and ordering of the even width at the two contacts. -/
structure Touch : Prop where
  eq : P.Q.Z (-P.G.a) = P.G.a * P.G.z *
    ((1 + P.G.a * P.G.h) * (1 + P.G.a * P.G.l)) * P.A.E (-P.G.a)
  rise : P.A.E (-P.G.a) ≤ P.A.E (-P.G.b)

theorem roof_pos : 0 < P.roof :=
  add_pos_of_pos_of_nonneg (add_pos P.G.δp P.G.Vp)
    (mul_nonneg (mul_pos P.G.mp P.G.Fp).le (le_max_left _ _))

theorem cost (H : P.Touch) :
    W P.G * P.Q.Z (-P.G.a) <
    P.G.a * P.G.z * ((1 + P.G.a * P.G.K) * (1 + P.G.a * P.G.N)) * P.roof := by
  have hs : W P.G * P.A.E (-P.G.a) < reserveRatio P.G P.G.a * P.roof :=
    (mul_le_mul_of_nonneg_left H.rise (Wp P.G).le).trans_lt
      ((P.Q.upper_E P.A).trans_le (mul_le_mul_of_nonneg_right (reserve_mono P.G)
        P.roof_pos.le))
  let G := P.G
  have hp := mul_pos (add_pos zero_lt_one (mul_pos G.ap G.hp))
    (add_pos zero_lt_one (mul_pos G.ap G.lp))
  rw [reserveRatio, div_mul_eq_mul_div, lt_div_iff₀ hp] at hs
  rw [H.eq]
  linarith only [mul_lt_mul_of_pos_left hs (mul_pos G.ap G.zp)]

end Profile

end
end SPR.N8.Projection445
