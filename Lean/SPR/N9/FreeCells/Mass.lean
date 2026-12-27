import SPR.N9.FreeCells.Tax

/-!
# Root ratio and an upper bound on the early mass
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem pi_ratio (h : Fits v t) (r : First f t) (u : Second p t) :
    val (hi (divD (axes v f p).pi f.I)
      (scale - divU (p.Beta + taxCap v f p) f.i)) ≤ t.π / t.i := by
  refine lower_hi (ratio_lower (pi_min h r u) r.I t.ip)
    (sub_clamp (div_pos (t.cp.trans t.cπ) t.ip).le unit.le
      (ratio_upper (addU u.Beta (tax_cap h r u)) r.i r.ip) ?_)
  rw [sub_div' t.ip.ne',one_mul]
  apply div_le_div_of_nonneg_right _ t.ip.le
  linarith only [t.even_eq]

theorem early_mass (h : Fits v t) (r : First f t) (u : Second p t) :
    t.μ ≤ val (axes v f p).mass := by
  have hm : 2 * (t.π / t.i) < 5 * (1 - t.μ) := by
    rw [← mul_div_assoc,div_lt_iff₀ t.ip]
    exact t.mass_limit
  refine upper_lo h.mass (le_trans ?_ (diff_upper unit.ge (cut_down 5 _)))
  rw [twice]
  norm_num only [Nat.cast_ofNat]
  refine le_trans ?_ (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pi_ratio h r u) (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) ≤ 5)) 1)
  linarith only [hm]

end SPR.N9.FreeCells
end
