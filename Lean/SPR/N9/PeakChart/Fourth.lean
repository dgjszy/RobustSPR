import SPR.N9.PeakChart.Endpoint
import SPR.N9.PeakChart.Price

/-!
# The fourth contact gives a test at the true even root

The last price factor changes under the projective map. Its numerator
can be fixed using the third weak root, which lies before this contact.
-/

noncomputable section
namespace SPR.N9.PeakChart
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable {M : Face} (q : Secant.Peak M)

local notation "J" => image q
local notation "D" => den q

theorem kt : K M < T q := by
  have hk : k M < M.t 6 := (div_lt_one (Pencil.tp M 6 (by decide))).mp (frame M).last
  exact (((E M).kg.trans (gk M)).trans hk).trans_le (M.strict.monotone q.hj)

def charge := (z M - P M - R M) / (D (K M) * D (s M))

theorem charge_pos : 0 < charge q := by
  exact div_pos (by linarith only [total M])
    (mul_pos (pos q (kt q)) (pos q ((sz M).trans (zt q))))

theorem charge_lt :
    1 + charge q / (J (K M) - J (v M)) < due M (v M) := by
  have tv := (middle M).2.2.trans (zt q)
  have dv := pos q tv
  have ds := pos q ((sv M).trans tv)
  have dk := pos q (kt q)
  have vk := sub_pos.mpr ((middle M).2.2.trans (E M).ik)
  have du : 0 < z M - P M - R M := by linarith only [total M]
  rw [due,charge,gap q (kt q) tv,add_lt_add_iff_left]
  field_simp
  exact anti q (sv M)

def factor := 17 / 12 * (D (e M) * (D (R M) * D (P M))) / (D (I M) * D (η M))

theorem factor_gt : 1 < factor q := by
  have ho := pos q ((ηe M).trans ((eP M).trans ((Pz M).trans (zt q))))
  have hp := mul_pos (pos q (it q)) ho
  rw [factor,one_lt_div hp]
  linarith only [hp,both q]

private theorem combine {x y a b m : ℝ} (hm : 1 < m)
    (hx : min 1 x < y) (ha : min 1 a < b) (hb : m * b < x) :
    min 1 (m * a) < y := by
  refine lt_of_le_of_lt (le_min (min_le_left _ _) ?_) hx
  refine le_trans ?_ hb.le
  rcases le_total a 1 with h | h
  · rw [min_eq_right h] at ha
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ha.le (by linarith only [hm]))
  rw [min_eq_left h] at ha
  exact (min_le_left _ _).trans (by nlinarith only [hm,ha])

theorem before :
    factor q * high (J (l M)) (J (K M)) (J (h M)) (charge q) (J (v M)) <
      low (J (r M)) (J (c M)) (J (s M)) (J (e M)) (J (v M)) := by
  have tv := (middle M).2.2.trans (zt q)
  have cv := sub_pos.mpr (strict q ((RiseData.cs M).trans (sv M)) tv)
  have ev := sub_pos.mpr (strict q (((eP M).trans (Ps M)).trans (sv M)) tv)
  have vl : v M < l M := (middle M).2.2.trans (zl M)
  have lv := sub_pos.mpr (strict q vl ((lh M).trans (ht q)))
  have hv := sub_pos.mpr (strict q (vl.trans (lh M)) (ht q))
  have hp := zero_lt_one.trans (factor_gt q)
  rw [high]
  refine lt_trans (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (charge_lt q) lv) hv) hp) ?_
  have di := pos q (it q)
  have do' := pos q ((ηe M).trans ((eP M).trans ((Pz M).trans (zt q))))
  rw [factor,low]
  field_simp
  linarith only [row_v q]

/-- A fourth-row test without the fourth abscissa. -/
theorem fourth :
    min 1 (factor q * high (J (l M)) (J (K M)) (J (h M)) (charge q) (J (z M))) <
      low (J (r M)) (J (c M)) (J (s M)) (J (e M)) (J (z M)) := by
  have vz := strict q (middle M).2.2 (zt q)
  have tv := (middle M).2.2.trans (zt q)
  have ts := (sv M).trans tv
  have cs := RiseData.cs M
  have cv := strict q (cs.trans (sv M)) tv
  have ev := strict q (((eP M).trans (Ps M)).trans (sv M)) tv
  exact combine (factor_gt q)
    (low_push (strict q (rc M) (cs.trans ts)) (strict q cs ts) cv ev vz)
    (high_push (charge_pos q) vz (strict q (zl M) ((lh M).trans (ht q)))
      (strict q (lk M) (kt q)) (strict q (lh M) (ht q))) (before q)

end SPR.N9.PeakChart
end
