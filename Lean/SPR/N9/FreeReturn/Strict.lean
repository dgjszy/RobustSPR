import SPR.N9.FreeBounds.Second
import SPR.N9.FreeCalc.Advance

/-!
# Strict updating of the retained share with truncated subtraction
-/

noncomputable section
namespace SPR.N9.FreeReturn
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

variable {q Q n d : ℕ}

theorem clipped_lt {x : ℝ} (hp : 0 < x) (h : val n - val d < x) :
    val (n - d) < x := by
  rw [Dyadic.sub]
  exact max_lt hp h

theorem keep_seed (hq : val q ≤ t.Q) (hd : 0 < val d)
    (he : t.Q * val n < val d * (t.Q + t.r)) :
    val (mulD q (divD n d - scale)) < t.r := by
  refine (prod_lower hq (le_refl (val (divD n d - scale)))).trans_lt ?_
  rw [Dyadic.sub,unit,mul_max_of_nonneg _ _ t.Qp.le,mul_zero]
  refine max_lt t.rp ((mul_le_mul_of_nonneg_left
    (sub_le_sub (div_lower n d) (le_refl (1:ℝ))) t.Qp.le).trans_lt ?_)
  rw [mul_sub,← mul_div_assoc,sub_lt_iff_lt_add,div_lt_iff₀ hd]
  linarith only [he]

theorem keep_base (hq : t.Q ≤ val Q) (hd : 0 < val d)
    (he : val n < val d * (t.Q + t.r)) :
    val (divD n d - Q) < t.r := by
  refine clipped_lt t.rp ?_
  have hh := (div_lower n d).trans_lt ((div_lt_iff₀' hd).mpr he)
  linarith only [hh,hq]

theorem cap_strict (hx : t.a < 1) (h : t.a * val d < val n) : t.a < val (cap n d) := by
  unfold cap
  split
  · exact hx.trans_eq unit.symm
  rename_i hd
  have hp := positive.mpr (Nat.pos_of_ne_zero (by simpa using hd : d ≠ 0))
  exact lo_strict (hx.trans_eq unit.symm) (((lt_div_iff₀ hp).mpr h).trans_le (div_upper n hp))


end SPR.N9.FreeReturn
end
