import SPR.N9.PoleHeight.Compare
import SPR.N9.EarlyFour.Line

/-!
# Transfer the three readings back to the real normalized upper spectrum

Only the gap between the last two weak poles requires the sign of the
third true root relative to j. No division by the residual is used.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open PoleHeight

variable (D : Frame)

def height (t : ℝ) :=
  PoleHeight.top D.L.m D.L.p D.m t / ((t - D.h) * (t - D.l))

namespace Live
variable {D} (h : D.Live)
include h

theorem heights :
    tri D.c D.d D.j (D.height D.c) (D.height D.d) (D.height D.j) ≤ 1 := by
  refine PoleHeight.bound (D.cs.trans D.sd) (D.dx.trans (D.xβ.trans D.βh))
    (D.hm.trans D.mj) (D.jδ.trans D.δl) _ _ _ ?_ ?_
  · exact mul_nonneg (h.global D.h) (sq_nonneg _)
  · exact mul_nonneg (h.global D.l) (sq_nonneg _)

theorem reading {t : ℝ} (ht : D.odd t = 0) (th : t ≠ D.h) (tl : t ≠ D.l) :
    D.height t * D.earlySquare t = D.earlyFour t * ((t - D.γ) * (t - D.δ)) := by
  have he := h.upper t
  rw [ht, mul_zero, add_zero] at he
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr th) (sub_ne_zero.mpr tl))
  unfold height
  rw [mul_right_comm, div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr th)
    (sub_ne_zero.mpr tl))]
  unfold P SPR.N8.Twin.Pair.val SPR.N8.Twin.quad weak high at he
  unfold PoleHeight.top earlyFour EarlyFour.value earlySquare
  linear_combination he

/-- The first pole costs strictly less than the early double square
whenever the four early roots have nonnegative total displacement. -/
theorem pole_cost (γj : D.γ < D.j) (hs : 2 * (D.a + D.b) ≤ D.r + D.s + D.ρ + D.π) :
    D.earlyFour D.c < D.earlySquare D.c := by
  have cd := D.cs.trans D.sd
  have dh := D.dx.trans (D.xβ.trans D.βh)
  have hj := D.hm.trans D.mj
  have dj := dh.trans hj
  have jl := D.jδ.trans D.δl
  have dl := dj.trans jl
  have dγ := D.dx.trans (D.xβ.trans (D.βk.trans D.kγ))
  have pd := D.πi.trans D.id'
  have bd := D.bc.trans cd
  have he {t : ℝ} (dt : D.d ≤ t) : D.earlyFour t < D.earlySquare t := by
    unfold earlyFour EarlyFour.value earlySquare
    rw [← neg_sub t D.a, ← neg_sub t D.b, neg_sq, neg_sq]
    exact PoleHeight.product D.ra D.aρ (D.ρη.trans D.ηb)
      (D.bc.trans D.cs) (D.bc.trans D.cπ) (D.sd.trans_le dt) (pd.trans_le dt) hs
  have hp {t : ℝ} (bt : D.b < t) : 0 < D.earlySquare t :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (D.ab'.trans bt).ne))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr bt.ne))
  have hd : D.height D.d < (D.d - D.γ) * (D.d - D.δ) := by
    apply (mul_lt_mul_iff_left₀ (hp bd)).mp
    rw [h.reading (by simp [odd]) dh.ne dl.ne, mul_comm _ (D.earlySquare D.d)]
    exact mul_lt_mul_of_pos_right (he le_rfl)
      (mul_pos_of_neg_of_neg (sub_neg.mpr dγ) (sub_neg.mpr (dj.trans D.jδ)))
  have hj' : (D.j - D.γ) * (D.j - D.δ) < D.height D.j := by
    apply (mul_lt_mul_iff_left₀ (hp (bd.trans dj))).mp
    rw [h.reading (by simp [odd]) hj.ne' jl.ne, mul_comm _ (D.earlySquare D.j)]
    exact mul_lt_mul_of_neg_right (he dj.le)
      (mul_neg_of_pos_of_neg (sub_pos.mpr γj) (sub_neg.mpr D.jδ))
  have hc := PoleHeight.first cd dj h.heights hd hj'.le
  have hn := mul_pos_of_neg_of_neg (sub_neg.mpr (cd.trans dγ))
    (sub_neg.mpr (cd.trans (dj.trans D.jδ)))
  apply (mul_lt_mul_iff_left₀ hn).mp
  rw [← h.reading (by simp [odd]) (cd.trans dh).ne (cd.trans dl).ne,
    mul_comm (D.earlySquare D.c)]
  exact mul_lt_mul_of_pos_right hc (hp D.bc)

end Live
end
end SPR.N9.Twelve.Frame
