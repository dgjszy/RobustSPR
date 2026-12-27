import SPR.N9.SingleEnclosure.Allowance

/-!
# Joint update on σ, o and the root b

The chord supplies an upper bound on b. The subtracted quotient
is rounded down, including in the case of a zero numerator.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof
variable {v : State} {t : Layout} {f : Early} (u : Laws t) (a : Fits v t) (h : First f t)
include u a h

theorem fee_room :
    t.o * val (fourth v f).fac < t.σ * val (fourth v f).rem := by
  have hh := (div_lt_iff₀ t.sigp).mp (rem u a h)
  exact (mul_le_mul_of_nonneg_left (factor_le a h) t.op.le).trans_lt
    (hh.trans_eq (mul_comm _ _))

theorem new_s : val (fourth v f).s ≤ t.σ := by
  refine lower_hi a.s (down t.sigp.le ?_)
  exact (prod_lower a.u le_rfl).trans (fee_room u a h).le

theorem new_U : t.o ≤ val (fourth v f).U := by
  have hp := positive_one (factor_pos v f)
  refine upper_lo a.U (le_trans ?_ (div_upper _ hp))
  apply (le_div_iff₀ hp).mpr
  exact (fee_room u a h).le.trans (prod_upper h.S le_rfl (nn _))

omit u in
theorem bot_le : 1 - t.s * t.q / t.b ≤ val (fourth v f).bot :=
  diff_upper unit.ge (ratio_lower (prod_lower h.g a.q)
    (t.bc.le.trans h.C) t.bp)

theorem bot_pos : 0 < val (fourth v f).bot := by
  have hh : t.s * t.q / t.b < t.b := by
    rw [div_lt_iff₀ t.bp,mul_comm t.s,← sq]
    exact u.pressure.span
  exact (sub_pos.mpr (hh.trans t.bw)).trans_le (bot_le a h)

theorem new_B : t.b < val (fourth v f).B := by
  have hp := sub_pos.mpr t.bw
  have hh := u.chord.trans_le (mul_le_mul_of_nonneg_left (bot_le a h) hp.le)
  have hn := prod_lower (prod_lower (new_s u a h) (d_le a)) (diff_lower unit.le h.Q t.q1.le)
  have hv := (div_lower _ _).trans_lt ((div_lt_iff₀ (bot_pos u a h)).mpr (hn.trans_lt hh))
  change t.b < val (lo f.C (scale-_))
  rw [small,sub,unit]
  exact lt_min (t.bc.trans_le h.C) ((lt_sub_comm.mp hv).trans_le (le_max_right _ _))

end SPR.N9.SingleEnclosure
end
