import SPR.N9.FreeCells.Third
import SPR.N9.FreeCalc.Head

/-!
# Truncated discriminant as a certified lower estimate for the second even distance
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem twice_need (h : Fits v t) : val (2 * v.need) ≤ 2 * t.μ := by
  rw [twice]
  linarith only [h.need]

theorem disc_cap {d z : ℕ} (hd : 1 ≤ 2 * t.μ) (h : val d ≤ 2 * t.μ - 1)
    (hz : (1 - t.μ) ^ 2 ≤ val z) :
    (1 - t.μ) ^ 2 / (4 * (2 * t.μ - 1) + 2 * (1 - t.μ) ^ 2) ≤ val (cap z (4 * d + 2 * z)) := by
  have hp := t.c_den hd
  refine guarded ((div_le_one hp).mpr ?_) ?_
  · linarith only [hd,sq_nonneg (1 - t.μ)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,sum,times,twice]
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul hz h (nn d) ((sq_nonneg _).trans hz)]

theorem disc_bound (h : Fits v t) (b : Third a t) :
    val (mulD a.pi (FreeCalc.disc v)) ≤ t.c := by
  unfold FreeCalc.disc
  split
  · rename_i hn
    have hg := unit.symm.trans_le (Dyadic.le.mpr (Nat.blt_eq.mp hn).le)
    have hh := twice_need h
    have hm := hg.trans hh
    have hc := disc_cap hm (diff_lower hh unit.ge hm)
      (sqH (diff_upper unit.ge h.need.le) (sub_nonneg.mpr t.μo.le))
    have ht := (div_le_one (t.c_den hm)).mpr
      (by linarith only [hm,sq_nonneg (1 - t.μ)] :
        (1 - t.μ) ^ 2 ≤ 4 * (2 * t.μ - 1) + 2 * (1 - t.μ) ^ 2)
    exact (prod_lower b.pi (diff_lower unit.le hc ht)).trans (t.c_disc hm).le
  · exact (prod_lower b.pi zero.le).trans (by rw [mul_zero]; exact t.cp.le)

theorem c_lower (h : Fits v t) (b : Third a t) : val (cmin v a) ≤ t.c := by
  have hu := (le_div_iff₀' (t.cp.trans t.cπ)).mpr t.c_total.le
  have hv := (le_div_iff₀' (t.cp.trans t.cπ)).mpr t.c_mass.le
  have hz := lower_hi (h.total.trans hu)
    (lower_hi (b.risk.trans (t.risk_lt.le.trans hu)) (h.need.le.trans hv))
  exact lower_hi ((prod_lower b.pi hz).trans_eq (mul_div_cancel₀ _ (t.cp.trans t.cπ).ne'))
    (disc_bound h b)


end SPR.N9.FreeCells
end
