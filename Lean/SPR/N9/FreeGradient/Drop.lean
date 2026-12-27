import SPR.N9.FreeRates.Fifth
import SPR.N9.FreeCalc.Slope

/-!
# The common capped loss at either of the last readings
-/

noncomputable section
namespace SPR.N9.FreeGradient
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}

theorem drop_guard {pr : ℕ} {s : ℝ} (h : Fits v t) (d : Fourth j t)
    (hs : val pr ≤ s) :
    t.dropAt s ≤ val (cap (mulU j.nu v.Q)
      (mulD (scale + v.Q) (scale + mulD pr (scale - j.nu)))) := by
  have he := mul_nonneg ((nn _).trans hs) (sub_nonneg.mpr t.νo.le)
  have hh := add_pos_of_pos_of_nonneg one_pos he
  have hp : 0 ≤ t.dropAt s :=
    div_nonneg (div_pos (mul_pos t.νp t.Qp) t.qp).le hh.le
  have ht : t.ν * t.Q / t.q ≤ 1 := by
    rw [div_le_one t.qp,t.q_eq]
    linarith only [mul_lt_of_lt_one_left t.Qp t.νo]
  have hu : t.dropAt s ≤ 1 :=
    (div_le_one hh).mpr (ht.trans (le_add_of_nonneg_right he))
  have hq := add_pos_of_pos_of_nonneg one_pos (nn v.Q)
  refine bounded hu hp ?_ (prod_lower (addL unit.le (le_refl (val v.Q)))
    (addL unit.le (prod_lower hs (diff_lower unit.le d.nu t.νo.le))))
  rw [mul_comm (1 + val v.Q),← mul_assoc,FreeUnit.Chart.dropAt,div_mul_cancel₀ _ hh.ne',
    t.q_eq,mul_div_assoc]
  have hr := mul_le_mul_of_nonneg_left (upfrac h.Q t.Qp.le one_pos) t.νp.le
  refine (mul_le_mul_of_nonneg_right hr hq.le).trans ?_
  rw [mul_assoc,div_mul_cancel₀ _ hq.ne']
  exact prod_upper d.nu le_rfl (nn _)

theorem bend_guard {rt : ℕ} {x : ℝ} (h : Fits v t) (d : Fourth j t)
    (hp : x ≤ 1) (hx : x ≤ min t.plain (t.bendAt (Real.sqrt (val rt)))) :
    x ≤ val (lo (cap (j.X - j.delta) (scale + v.q - j.X))
      (cap (j.X - j.delta) (mulD v.q (sqD (sqD (scale + rootD rt)))))) := by
  rcases le_total x 0 with ht|ht
  · exact ht.trans (nn _)
  have hh := t.ξπ.trans (t.πi.trans (t.io.trans (t.ko.trans (t.kn.trans t.nq))))
  have hm := diff_upper d.X d.delta
  have hz := sqL (sqL (addL unit.le (SingleEnclosure.rootL (le_refl (val rt)))))
  rw [← pow_mul] at hz
  have hb := mul_pos t.Qp (pow_pos (add_pos_of_pos_of_nonneg one_pos
    (Real.sqrt_nonneg (val rt))) 4)
  exact upper_lo (bounded hp ht (((le_div_iff₀ (sub_pos.mpr hh)).mp
    (hx.trans (min_le_left _ _))).trans hm)
    (diff_lower ((addL unit.le h.q).trans_eq t.q_eq.symm) d.X hh.le))
    (bounded hp ht (((le_div_iff₀ hb).mp (hx.trans (min_le_right _ _))).trans hm)
      (prod_lower h.q hz))


end SPR.N9.FreeGradient
end
