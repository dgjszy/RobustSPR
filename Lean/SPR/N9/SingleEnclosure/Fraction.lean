import SPR.N9.SingleEnclosure.Poles

/-!
# Two consequences of the same fourth - contact inequality

Use a lower estimate r of the charge fraction. The first inequality
bounds the inverse pole. The second bounds the ratio after cancellation
of the strictly positive excess o.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleRatio (ratio)

def goods (t : Layout) := (1 - t.κ) * (1 - t.N)
def fraction (t : Layout) := t.o / (1 + t.o) * t.overhead * goods t / (t.σ * (1 + t.offset))
def supply (t : Layout) := (1 - t.a) * (1 + t.o) * t.σ * (1 + t.offset)

variable {t : Layout} {r : ℝ}

theorem goods_pos (t : Layout) : 0 < goods t :=
  mul_pos (sub_pos.mpr (κ1 t)) (sub_pos.mpr (N1 t))

theorem ratio_pos (t : Layout) : 0 < ratio t :=
  div_pos (sub_pos.mpr t.ws) (sub_pos.mpr t.up)

theorem ratio_one (t : Layout) : ratio t ≤ 1 :=
  (div_le_one (sub_pos.mpr t.up)).mpr (sub_le_sub t.su.le le_rfl)

theorem before (u : Laws t) :
    t.o * t.overhead * goods t * t.firstBid < (1 + t.o) * t.σ * (1 + t.offset) * (t.u - 1) := by
  have hh := u.price
  rw [Layout.fee,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_lt_iff₀ t.sigp] at hh
  unfold goods Layout.firstBid
  linarith only [hh]

theorem fraction_bound (u : Laws t) (hr : r ≤ fraction t) :
    r * t.firstBid < t.u - 1 := by
  refine (mul_le_mul_of_nonneg_right hr t.first_pos.le).trans_lt ?_
  unfold fraction
  have ho := add_pos one_pos t.op
  have hd := mul_pos t.sigp (add_pos one_pos t.offset_pos)
  field_simp
  rw [div_lt_iff₀ hd]
  linarith only [before u]

theorem fraction_one (u : Laws t) (hr : r ≤ fraction t) : r < 1 := by
  apply (mul_lt_mul_iff_left₀ t.first_pos).mp
  have hh := fraction_bound u hr
  rw [one_mul,Layout.firstBid]
  exact hh.trans ((sub_lt_self _ one_pos).trans (lt_add_of_pos_right _ t.rebate_pos))

theorem pole_constraint (u : Laws t) (hr : r ≤ fraction t) :
    t.T * (1 + r * t.rebate) ≤ 1 - r := by
  have hh := fraction_bound u hr
  have hu := one_pos.trans t.up
  rw [Layout.T,div_mul_eq_mul_div,div_le_iff₀ hu]
  unfold Layout.firstBid at hh
  linarith only [hh]

theorem ratio_constraint (u : Laws t) (hr : r ≤ fraction t) :
    ratio t * (t.overhead * goods t * (1 + t.rebate)) ≤ supply t * (1 - r) := by
  have hh : ratio t * (t.overhead * goods t * t.firstBid) < supply t := by
    rw [ratio,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr t.up),← o_mul t,supply]
    linarith only [mul_lt_mul_of_pos_left (before u) (sub_pos.mpr t.aw)]
  have he := mul_lt_mul_of_pos_right hh (sub_pos.mpr (fraction_one u hr))
  have hp := mul_pos (ratio_pos t) (mul_pos t.overhead_pos (goods_pos t))
  have hn : 1 + t.rebate ≤ t.firstBid * (1 - r) := by
    have ht := fraction_bound u hr
    unfold Layout.firstBid at ht ⊢
    linarith only [ht]
  linarith only [he,mul_le_mul_of_nonneg_left hn hp.le]

end SPR.N9.SingleEnclosure
end
