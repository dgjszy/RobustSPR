import SPR.N9.FreeCells.Disc

/-!
# Mass and increment estimates guarded by positivity and the half threshold
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem quot_upper {d X : ℕ} (r : First f t) (hd : 0 < val d) (hc : val d ≤ t.c)
    (hx : t.ξ ≤ val X) :
    1 + t.ξ * (1 / val d - 1 / t.i) ≤ val (scale + (divU X d - divD X f.I)) := by
  have hh := hc.trans (t.cπ.trans t.πi).le
  have hp := sub_nonneg.mpr (one_div_le_one_div_of_le hd hh)
  refine addU unit.ge ((mul_le_mul_of_nonneg_right hx hp).trans ?_)
  rw [mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one]
  exact diff_upper (div_upper X hd) (ratio_lower le_rfl r.I t.ip)

theorem mass_up {d X y : ℕ} (h : Fits v t) (r : First f t)
    (hd : 0 < val d) (hc : val d ≤ t.c) (hx : t.ξ ≤ val X) (hy : val y ≤ t.η) :
    t.μ ≤ val (divU (scale + (divU X d - divD X f.I))
      (2 * scale + mulD y (divD scale d + divD (2 * scale) (scale + v.Q)))) := by
  have he : val (2 * scale) = 2 := by rw [twice,unit,mul_one]
  have hl := addL he.le (prod_lower hy (addL (ratio_lower unit.le le_rfl hd)
    (ratio_lower he.le (t.q_eq.trans_le (addU unit.ge h.Q)) t.qp)))
  have hp : 0 < val (2 * scale + mulD y (divD scale d + divD (2 * scale) (scale + v.Q))) := by
    rw [sum,he]
    exact add_pos_of_pos_of_nonneg (by norm_num) (nn _)
  exact ((le_div_iff₀ (hp.trans_le hl)).mpr (t.mass_quotient hd hc).le).trans
    (ratio_upper (quot_upper r hd hc hx) hl hp)

theorem delta_low {y : ℕ} (h : Fits v t) (b : Third a t) (hy : val y ≤ t.η) :
    val (if Nat.ble scale (2 * v.need) then
      hi v.delta (mulD (2 * v.need - scale) (cmin v a) + mulD v.need y)
      else v.delta) ≤ t.Δ := by
  split
  · rename_i hh
    have hd := unit.symm.trans_le ((Dyadic.le.mpr (Nat.ble_eq.mp hh)).trans (twice_need h))
    exact lower_hi h.delta ((addL (prod_lower (diff_lower (twice_need h) unit.ge hd)
      (c_lower h b)) (prod_lower h.need.le hy)).trans t.mass_delta.le)
  · exact h.delta


end SPR.N9.FreeCells
end
