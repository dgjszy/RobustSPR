import SPR.N8.Scale44.Price
import SPR.N8.Bridge112.Slope
import SPR.N8.Scale44.Rate

/-!
# Transport of the two strict early readings
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

namespace Distances

variable (U : Distances)

theorem difference {x v y t : ℝ} (hx : U.R * x = U.P.s - v) (hy : U.R * y = U.P.s - t) :
    U.R * (x - y) = t - v := by rw [mul_sub,hx,hy]; ring

theorem inverse {x v : ℝ} (hx : x * (v - U.P.s) = U.R) (hp : 0 < x) :
    U.R * U.P.right v = x / (1 + U.G.w * x) := by
  have he := U.far U.w hx
  have hw := U.G.wp
  have hh : 0 < v - U.P.w := pos_of_mul_pos_right
    (he.trans_gt (mul_pos U.rp (by positivity))) hp.le
  unfold Bridge112.Positions.right
  field_simp
  linarith only [he]

def allowance := 1 - (U.P.w - U.P.η) * (U.P.right U.P.β + U.P.right U.P.N)

theorem alpha : U.allowance =
    1 - (U.G.i - U.G.w) * (U.G.K / (1 + U.G.w * U.G.K) + U.G.N / (1 + U.G.w * U.G.N)) := by
  rw [allowance,← U.difference U.i U.w,mul_comm U.R,
    mul_assoc,mul_add,U.inverse U.K U.G.Kp,U.inverse U.N U.G.Np]

theorem early
    (hc : U.P.gain U.P.b * ((U.P.w - U.P.b) / (U.P.w - U.P.a)) < (U.P.c - U.P.b) / (U.P.c - U.P.a))
    (ht : (U.P.w - U.P.η) * (U.P.c - U.P.a) * U.P.gain U.P.w / ((U.P.w - U.P.c) * (U.P.w - U.P.a)) <
      U.allowance) : Early U.G := by
  refine ⟨U.price_bound,?_,?_⟩
  · have hh := hc
    rw [U.gain U.b,← U.difference U.b U.w,← U.difference U.a U.w,
      ← U.difference U.b U.c,← U.difference U.a U.c,
      mul_div_mul_left _ _ U.rp.ne',mul_div_mul_left _ _ U.rp.ne'] at hh
    exact hh
  · have hh := ht
    rw [U.gain U.w,← U.difference U.i U.w,← U.difference U.a U.c,
      ← U.difference U.c U.w,← U.difference U.a U.w,U.alpha] at hh
    have hr := U.rp
    have hw := sub_pos.mpr U.G.wa
    have hc := sub_pos.mpr U.G.wc
    convert hh using 1
    field_simp

end Distances

namespace Units

variable (U : Units)

theorem difference {x v y t : ℝ} (hx : U.R * x = U.P.s - v) (hy : U.R * y = U.P.s - t) :
    U.R * (x - y) = t - v := U.coordinates.difference hx hy

theorem early : Early U.G :=
  U.coordinates.early U.P.chord (U.P.toll.trans U.P.slope_cost)

end Units

end
end SPR.N8.Scale44
