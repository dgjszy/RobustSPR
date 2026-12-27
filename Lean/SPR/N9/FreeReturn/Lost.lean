import SPR.N9.FreeReturn.Strict

/-!
# The short contact stays strictly below the rounded reflection limit
-/

noncomputable section
namespace SPR.N9.FreeReturn
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

def loss0 (v : State) (f : FreeCalc.Range) :=
  divD (mulD (scale - f.W) v.q) (scale + v.q)

theorem loss_low (h : Fits v t) (r : First f t) : val (loss0 v f) ≤ t.basic := by
  have hp := add_pos_of_pos_of_nonneg one_pos (nn v.q)
  have hh := ratio_lower (prod_lower (diff_lower unit.le r.W t.wo.le)
    (le_refl (val v.q))) (addU unit.ge le_rfl) hp
  refine hh.trans ?_
  rw [FreeUnit.Chart.basic,t.q_eq,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (upfrac h.q (nn _) one_pos) (sub_nonneg.mpr t.wo.le)

theorem threshold {n m : ℕ} (h : Fits v t) (r : First f t)
    (hc : val n ≤ t.cost) (hm : t.μ ≤ val m) :
    t.lost < val (scale - divD (divD n m) (scale - loss0 v f)) := by
  have hb := sub_pos.mpr t.basic_lt
  have hh := ratio_lower (ratio_lower hc hm t.μp) (diff_upper unit.ge (loss_low h r)) hb
  refine lt_of_lt_of_le ?_ (diff_upper unit.ge hh)
  rw [lt_sub_comm,div_lt_iff₀ hb]
  linarith only [t.lost_cost]

theorem restrict_a {n : ℕ} (r : First f t) (hn : t.lost < val n) :
    t.a < val (cap (mulU f.W n) (mulU f.W n + scale - f.W)) := by
  have hi : t.i = 1 - t.a := by linarith only [t.a_eq]
  have he := (div_lt_iff₀ (mul_pos t.ip t.wp)).mp hn
  have hp := (mul_pos t.ap (sub_pos.mpr t.wo)).trans he
  have ht := pos_of_mul_pos_left hp (mul_pos t.ip t.wp).le
  have hu := prod_upper r.W le_rfl ht.le
  have hv := mul_le_mul_of_nonneg_left hu t.ip.le
  have hh : t.a * (val (mulU f.W n) + 1 - val f.W) < val (mulU f.W n) := by
    rw [hi] at hv he
    linarith only [hv,he,mul_le_mul_of_nonneg_left r.W t.ap.le]
  apply cap_strict (t.head.trans t.wo)
  rw [Dyadic.sub,sum,unit,mul_max_of_nonneg _ _ t.ap.le,mul_zero]
  exact max_lt ((mul_pos t.wp ht).trans_le hu) hh


end SPR.N9.FreeReturn
end
