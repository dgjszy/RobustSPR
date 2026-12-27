import SPR.N9.FreeCells.Fourth
import SPR.N9.FreeCalc.Prices

/-!
# The odd penalty retains the shared last distance in numerator and denominator
-/

noncomputable section
namespace SPR.N9.FreeRates
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}

theorem increasing {k K d D : ℝ} (hk : 0 < k) (hu : k ≤ K)
    (hd : 0 < d) (hv : d ≤ D) :
    d / (K * (K + d)) ≤ D / (k * (k + D)) := by
  have ht := hk.trans_le hu
  rw [mul_comm K,← div_div,mul_comm k,← div_div]
  have hb := (upfrac hv hd.le ht).trans (div_le_div_of_nonneg_left (hd.le.trans hv)
    (add_pos hk (hd.trans_le hv)) (add_le_add_left hu _))
  exact (div_le_div_of_nonneg_right hb ht.le).trans
    (div_le_div_of_nonneg_left (by have := hd.trans_le hv; positivity) hk hu)

theorem unit_product {k d : ℕ} (hk : 1 ≤ val k) (hd : 1 ≤ val d) :
    0 < val (mulD k d) := by
  have hs : 0 < scale * scale / scale := by decide
  have hu := Dyadic.le.mp (unit.le.trans hk)
  have hv := Dyadic.le.mp (unit.le.trans hd)
  exact positive.mpr (hs.trans_le (Nat.div_le_div_right (Nat.mul_le_mul hu hv)))

theorem odd_part (h : Fits v t) (r : First f t) (b : Third a t) :
    t.p₀*(t.n - t.ξ) / (t.k * (t.k + (t.n - t.ξ))) ≤
      val (divU (mulU a.p0 (f.N - v.x)) (mulD f.k (f.k + f.N - v.x))) := by
  have hk : 1 ≤ val f.k := by
    rw [FreeCalc.Range.k,sum,unit]
    exact le_add_of_nonneg_right (nn _)
  have hn := sub_pos.mpr ((xi_lt t).trans t.kn)
  have he := diff_upper r.N h.x
  have hc := Dyadic.le.mp (h.x.trans (((xi_lt t).trans t.kn).le.trans r.N))
  rw [Nat.add_sub_assoc hc, mul_div_assoc]
  have hh := increasing (one_pos.trans_le hk) r.k hn he
  refine (mul_le_mul_of_nonneg_left hh t.pp.le).trans ?_
  rw [← mul_div_assoc]
  exact ratio_upper (prod_upper b.p0 le_rfl (nn _))
    (prod_lower le_rfl (addL le_rfl le_rfl))
    (unit_product hk (by rw [sum]; exact hk.trans (le_add_of_nonneg_right (nn _))))


end SPR.N9.FreeRates
end
