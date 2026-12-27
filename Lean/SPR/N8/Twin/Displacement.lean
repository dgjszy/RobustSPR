import SPR.N8.Twin.Descent
import SPR.N8.Twin.Slope
import SPR.N8.Twin.Height
import SPR.N8.Twin.Harmonic

/-!
# Bounding displacement without choosing any complex roots

Use the radius measured from c in the derivative estimate. A real
translation of reciprocal gaps then gives the cubic inequality.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

def rad := Real.sqrt (P.B.val P.c)

theorem rad_sq : P.rad ^ 2 = P.B.val P.c := Real.sq_sqrt (P.B.nn P.cp.le)

theorem rad_ge : P.B.m - P.c ≤ P.rad := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [P.rad_sq,sub_sq_comm]
  exact P.B.lower (P.bp.trans P.bm).le _

theorem control {t : ℝ} (hm : P.y < P.B.m) (hc : P.c < t) (ht : t < P.y) :
    2 * (P.B.m - t) / P.B.val t ≤ 2 / (P.rad - (t - P.c)) := by
  have hr : t-P.c < P.rad := by linarith only [P.rad_ge,ht,hm]
  have h := mul_nonneg (sub_nonneg.mpr P.rad_ge)
    (show 0 ≤ P.rad+(t-P.c) by linarith only [hc,hr])
  rw [div_le_div_iff₀ (P.valpos hm ht.le) (sub_pos.mpr hr)]
  have hh := P.rad_sq
  unfold Pair.val quad at hh ⊢
  linarith only [hh,h]

theorem center : 5 * (P.B.m - P.c) < 2 * P.W + 3 * (P.y - P.c) := by
  rcases le_or_gt P.B.m P.y with hm|hm
  · linarith only [P.WN,P.yn,hm]
  obtain ⟨t,ht,he⟩ := P.interior hm
  have hc := P.cx.trans ht.1
  have hi := he.trans_le (P.control hm hc ht.2)
  have hh : t-P.c < P.rad := by linarith only [P.rad_ge,ht.2,hm]
  have hp := radius_bound (sub_pos.mpr hc)
    (sub_lt_sub_right (ht.2.trans P.yg) P.c)
    (sub_lt_sub_right (ht.2.trans P.yj) P.c)
    (sub_lt_sub_right (ht.2.trans P.yn) P.c)
    hh P.wp (by rw [P.rad_sq]; exact P.retained) (by simpa only [sub_sub_sub_cancel_right] using hi)
  linarith only [hp,P.rad_ge,ht.2]

/-- Either terminal pattern supplies both required lower bounds. -/
structure Late (m : ℝ) : Prop where
  after : P.d ≤ m
  high : P.y+P.H ≤ 2*m

def move (m : ℝ) := max 0 (P.B.m-m)

theorem charge {m : ℝ} (h : P.Late m) (he : 0 < P.move m) :
    P.move m ≤ 2 * (P.W - (P.H - P.c)) / 5 ∧ P.d + P.move m ≤ P.B.m := by
  have ht : 0 < P.B.m-m := (lt_max_iff.mp he).resolve_left (lt_irrefl _)
  rw [move,max_eq_right ht.le]
  constructor
  · linarith only [h.high,h.after,P.yd,P.center]
  · linarith only [h.after]

end Data

end
end SPR.N8.Twin
