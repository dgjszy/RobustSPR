import SPR.N9.SingleEnclosure.Fraction

/-!
# Rounding a simultaneous constraint at any fixed cutoff

The two denominator bounds are multiplied before taking a quotient.
A zero lower bound in the ratio estimate simply retains the unit cap.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof
variable {v : State} {f : Early} {w : Fourth} {t : Layout} {k N om al : ℕ}

def both (k N : ℕ) := mulD (scale - k) (scale - N)

def debit (v : State) (f : Early) (w : Fourth) (k N om : ℕ) :=
  divD (pre (divD v.u (scale + v.u)) w.fac (both k N)) (mulU f.S (scale + om))

theorem share_o (a : Fits v t) :
    val (divD v.u (scale + v.u)) ≤ t.o / (1 + t.o) := by
  rw [add_comm scale,add_comm 1]
  exact lower_of_pair a.u unit.ge zero_le_one

theorem both_le (hk : t.κ ≤ val k) (hn : t.N ≤ val N) :
    val (both k N) ≤ goods t :=
  prod_lower (diff_lower unit.le hk (κ1 t).le) (diff_lower unit.le hn (N1 t).le)

theorem debit_le (a : Fits v t) (h : First f t) (b : Second w t)
    (hk : t.κ ≤ val k) (hn : t.N ≤ val N) (ho : t.offset ≤ val om) :
    val (debit v f w k N om) ≤ fraction t := by
  have hp := add_pos one_pos t.offset_pos
  exact ratio_lower (prod_lower (prod_lower (share_o a) b.fac) (both_le hk hn))
    (prod_upper h.S (addU unit.ge ho) hp.le) (mul_pos t.sigp hp)

structure Caps (b : Limit) (t : Layout) : Prop where
  rat : SingleRatio.ratio t ≤ val b.rat
  T : t.T ≤ val b.T

theorem limit_caps (u : Laws t) (a : Fits v t) (h : First f t) (b : Second w t)
    (hk : t.κ ≤ val k) (hn : t.N ≤ val N) (ho : t.offset ≤ val om)
    (ha : val al ≤ t.rebate) (rl tl : ℕ) :
    Caps (limit v f w k N om al rl tl) t := by
  have hr := debit_le a h b hk hn ho
  have hf := (fraction_one u hr).le
  have hh := diff_upper unit.ge (le_refl (val (debit v f w k N om)))
  constructor
  · refine le_trans ?_ (hi_right _ _)
    apply guarded (ratio_one t)
    have hl := prod_lower (prod_lower b.fac (both_le hk hn)) (addL unit.le ha)
    have hp := (add_pos one_pos t.op).le
    have he := prod_upper (prod_upper (diff_upper unit.ge h.a) (addU unit.ge b.U) hp)
      h.S t.sigp.le
    have hm := mul_nonneg (add_pos one_pos t.offset_pos).le (sub_nonneg.mpr hf)
    have ht := mul_le_mul_of_nonneg_left hl (ratio_pos t).le
    refine (ht.trans (ratio_constraint u hr)).trans ?_
    unfold supply
    rw [mul_assoc _ (1 + t.offset)]
    exact prod_upper he (prod_upper (addU unit.ge ho) hh (sub_nonneg.mpr hf)) hm
  refine le_trans ?_ (hi_right _ _)
  apply guarded (t.TI.trans t.I1).le
  have hm := addL unit.le (prod_lower (le_refl (val (debit v f w k N om))) ha)
  exact ((mul_le_mul_of_nonneg_left hm t.Tp.le).trans (pole_constraint u hr)).trans hh

end SPR.N9.SingleEnclosure
end
