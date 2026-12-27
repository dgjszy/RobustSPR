import SPR.N9.FreeCells.Charge

/-!
# Three lower bounds on the same remaining share
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem share_charge (v : State) (h : Fits v t) (r : First f t) (u : Second p t) :
    val (divD (mulD f.m (axes v f p).ch) (scale - v.d)) ≤ t.r₁ := by
  have hd := sub_pos.mpr t.Do
  refine (ratio_lower (prod_lower r.m (charge_lower v r u)) (diff_upper unit.ge h.d) hd).trans ?_
  rw [div_le_iff₀ hd,← mul_div_assoc,div_le_iff₀ (one_pos.trans t.ch_gt),mul_one]
  exact t.κ_share.le

theorem share_gap (h : Fits v t) (r : First f t) (u : Second p t) :
    val (FreeCalc.small (divD f.m (scale - v.d)) p.X f.e) ≤ t.r₁ := by
  unfold FreeCalc.small
  split
  · exact zero.le.trans t.r₁p.le
  rename_i he
  have hh := positive.mpr (Nat.pos_of_ne_zero (by simpa using he : f.e ≠ 0))
  have hd := sub_pos.mpr t.Do
  exact sub_clamp t.r₁p.le (ratio_lower r.m (diff_upper unit.ge h.d) hd)
    (ratio_upper u.X r.e hh) (sub_le_iff_le_add.mpr ((div_le_iff₀ hd).mpr t.gap_share.le))

theorem spread_ge (t : FreeUnit.Chart) : 1 < 1 + t.H * t.coeff :=
  lt_add_of_pos_right _ (mul_pos t.Hp (div_pos (add_pos (add_pos t.qp t.Ap) t.ξp) t.Pₐp))

theorem share_lower (h : Fits v t) (r : First f t) (u : Second p t) :
    val (axes v f p).rlo ≤ t.r₁ := by
  refine lower_hi (share_charge v h r u) (lower_hi (share_gap h r u) ?_)
  have hp := one_pos.trans (spread_ge t)
  refine (ratio_lower (diff_lower unit.le h.S t.so.le)
    (prod_upper h.S u.spread hp.le) (mul_pos t.sp hp)).trans ?_
  rw [div_le_iff₀ (mul_pos t.sp hp)]
  linarith only [t.s_share]


end SPR.N9.FreeCells
end
