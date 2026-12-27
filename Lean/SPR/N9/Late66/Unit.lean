import SPR.N9.Late66.Rates
import SPR.N9.Large66.Reject

/-!
# The same distance map for every log slope
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

variable (T : Marked L) (I : Plot L)

def r (x : ℝ) := x/(1-x)
def time (G : Gaps) := G.V/(1+G.V)

theorem r_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < r x :=
  div_pos hx (sub_pos.mpr hx')

theorem r_lt {x y : ℝ} (h : x < y) (hy : y < 1) : r x < r y := by
  rw [r,r,div_lt_div_iff₀ (sub_pos.mpr (h.trans hy)) (sub_pos.mpr hy)]
  linarith only [h]

theorem time_pos (G : Gaps) : 0 < time G := div_pos G.vp (add_pos one_pos G.vp)
theorem time_one (G : Gaps) : time G < 1 :=
  (div_lt_one (add_pos one_pos G.vp)).mpr (lt_add_of_pos_left _ one_pos)

include T

theorem pole {x : ℝ} (h : L.p < x) : 1/(x-L.p) = r (1/(x-L.v)) := by
  have hp := sub_pos.mpr h
  have hx := sub_pos.mpr (L.vp.trans h)
  have hy : 0 < 1-1/(x-L.v) :=
    sub_pos.mpr ((div_lt_one hx).mpr (T.unit ▸ sub_lt_sub_right h L.v))
  rw [r,div_eq_div_iff hp.ne' hy.ne']
  field_simp
  linarith only [T.unit]

theorem past {x : ℝ} (h : x < L.p) : 1/(L.p-x) = 1+r (x-L.v) := by
  have hx : 1-(x-L.v) = L.p-x := by linarith only [T.unit]
  have hp := sub_pos.mpr h
  rw [r,hx]
  field_simp
  linarith only [T.unit]

theorem time_at : time (T.distances I) = 1-1/L.p := by
  change L.v/(1+L.v) = _
  rw [show 1+L.v = L.p by linarith only [T.unit]]
  have hh := L.pp
  field_simp
  linarith only [T.unit]

theorem cap_at : cap L ≤ 2+r (T.distances I).H-time (T.distances I) := by
  have hh := cap_le L
  rw [past T (L.hm.trans L.mp)] at hh
  rw [time_at]
  change _ ≤ 2+r (L.h-L.v)-(1-1/L.p)
  linarith only [hh]

theorem base_at :
    base I = I.slope L.p + front I +
      2*(1+r (T.distances I).ω-r (T.distances I).q) := by
  rw [base,Plot.e,Plot.q,past T I.Ωp,pole T I.pZ]
  rfl

theorem clean_at :
    clean I = r (T.distances I).ℓ-r (T.distances I).w+2*r (T.distances I).i := by
  rw [clean,pole T L.pl,pole T L.pw,show 2/(I.W-L.p)=2*(1/(I.W-L.p)) by ring,pole T I.pW]
  rfl

end
end SPR.N9.Late66
