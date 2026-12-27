import SPR.N9.FifthGain.OddBound
import SPR.N9.FifthGain.EvenBound

/-!
# The fifth contact controls the second via both ordinary widths

The odd comparison is made at b and η, the even comparison at b and R.
Their product cancels the two upper triples in the same second row.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

def leftB (t : ℝ) := t * (c M - t) * (η M - t)
def rightB (t : ℝ) := (t - r M) * (s M - t) * (R M - t)

set_option maxHeartbeats 600000 in
-- Normalizing the product retains both triples and the two leading coefficients.
theorem second_value :
    commonFee M (b M) * leftB M (b M) * (lowEven M (b M) * lower M (b M)) =
    rightB M (b M) * ψ M (b M) * (highEven M (b M) * discountAt M (b M)) := by
  have hz := bz M
  have hs := mul_pos (show 0 < pe M from M.lead false) (sub_pos.mpr (lt₇ M hz))
  have hc := congrArg (fun x : ℝ => x * (b M * core M (b M))) (actual M hz)
  have hr := congrArg (fun x : ℝ => x * (g M - b M) * (d M - b M)) (second_eq M)
  dsimp only at hc hr
  have he : commonFee M (b M) *
      (pe M * (E M).κ * (N M - b M) * (w M 7 - b M) * (n M - b M)) *
        (b M * core M (b M)) =
    pe M * (atB M (b M) * (E M).μ * (δ M - b M)) * (w M 7 - b M) *
      (g M - b M) * (d M - b M) := by
    rw [hc,hr]
    ac_rfl
  rw [ψ,← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr (hz.trans (zl M))).ne']
  apply mul_right_cancel₀ hs.ne'
  have ht := congrArg (fun x : ℝ => x * (z M - b M) * (K M - b M)) he
  simpa only [leftB,rightB,lowEven,lower,highEven,discountAt,atB,core,mul_assoc,
    mul_left_comm,mul_comm] using ht

theorem second_fifth :
    signal M (f M) * leftB M (b M) < rightB M (b M) * ψ M (b M) := by
  have hz := bz M
  have ha := (bR M).trans (Rη M)
  have hb : 0 < b M := tp M 1 (by decide)
  have hp : 0 < leftB M (b M) :=
    mul_pos (mul_pos hb (sub_pos.mpr (bc M))) (sub_pos.mpr ha)
  have hq : 0 < rightB M (b M) :=
    mul_pos (mul_pos (sub_pos.mpr (rb M)) (sub_pos.mpr (b_s M))) (sub_pos.mpr (bR M))
  have ht := (after M).trans (common_decreasing M (hz.trans ((ig M).trans (gf M))) le_rfl).2
  have h₁ := even_charge M hb.le (bR M)
  have h₂ := discount M hb.le ha
  have hg := hz.trans ((ig M).trans ((H M).si.trans ((H M).ik.trans (H M).kg)))
  have hd : 0 < discountAt M (b M) := mul_pos (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hg))
    (sub_pos.mpr (hg.trans (H M).gd))
  have hl := (low_step M (bR M)).1.trans (low_step M (bR M)).2
  refine (mul_lt_mul_of_pos_right ht hp).trans ?_
  apply lt_of_mul_lt_mul_right _ (mul_pos hl (hd.trans h₂)).le
  rw [second_value]
  exact mul_lt_mul_of_pos_left (mul_lt_mul h₁ h₂.le hd hl.le)
    (mul_pos hq (ψ_pos M (hz.trans (zl M))))

theorem second_lock (h : lifted M) : leftB M (b M) < rightB M (b M) := by
  have hl := (bz M).trans (zl M)
  have hv := sub_pos.mpr hl
  have hf := sub_pos.mpr (fl M)
  have hb : 0 < b M := tp M 1 (by decide)
  have ha : (l M - b M) * (l M - f M) ≤ highResidue M :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (ab M).le _) hf.le).trans h
  have hm : ψ M (b M) ≤ ψ M (f M) := by
    have hc := sub_pos.mpr ((bz M).trans ((ig M).trans (gf M)))
    rw [ψ_eval M hl,ψ_eval M (fl M)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha hc.le]
  have hq := hm.trans_lt
    (lt_mul_of_one_lt_left (ψ_pos M (fl M)) (rising M (implies_rise M h)).1)
  have hp : 0 < leftB M (b M) :=
    mul_pos (mul_pos hb (sub_pos.mpr (bc M))) (sub_pos.mpr ((bR M).trans (Rη M)))
  apply lt_of_mul_lt_mul_right _ (ψ_pos M hl).le
  rw [mul_comm (leftB M (b M))]
  exact (mul_lt_mul_of_pos_right hq hp).trans (second_fifth M)

end SPR.N9.FifthGain
end
