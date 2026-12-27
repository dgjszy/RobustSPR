import SPR.N9.Fall.Cost

/-!
# Reading the actual upper-odd, lower-even spectrum at either contact
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


def block (t : ℝ) := (t-F.r)*(t-F.s)*(t-F.α)
def odd (t : ℝ) := t*(t-F.c)*(t-F.ξ)
def amount (t : ℝ) := F.amp * F.price t

private theorem raw_cost {t : ℝ} (hz : (F.D.Q false true).eval t = 0) :
    F.X.coeff 4 * F.E.coeff 4 * F.block t * (t-F.i) * ((F.h-t)*(F.k-t)) * (F.l-t)*(F.n-t) =
    F.C.coeff 4 * F.H'.coeff 4 * F.odd t * (t-F.A) * (F.d-t) *
      (F.j-t)*(F.z-t)*(F.N-t)*(F.W-t) := by
  rw [Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X,F.valid.weak_eval,
    F.valid.weak_eval,F.valid.edge_eval,F.valid.edge_eval] at hz
  change (F.X.coeff 4*((t-F.r)*(t-F.s)*(t-F.h)*(t-F.l)))*
    (F.E.coeff 4*((t-F.α)*(t-F.i)*(t-F.k)*(t-F.n)))+
    t*(F.C.coeff 4*((t-F.c)*(t-F.d)*(t-F.j)*(t-F.z)))*
    (F.H'.coeff 4*((t-F.ξ)*(t-F.A)*(t-F.N)*(t-F.W))) = 0 at hz
  rw [← neg_sub F.h,← neg_sub F.l,← neg_sub F.n,← neg_sub F.k,← neg_sub F.d,
    ← neg_sub F.j,← neg_sub F.z,← neg_sub F.N,← neg_sub F.W] at hz
  simp only [neg_mul,mul_neg,neg_neg,← sub_eq_add_neg,sub_eq_zero] at hz
  unfold odd block
  convert hz using 1 <;> ac_rfl

theorem balance {t : ℝ} (ht : t ≤ F.v) (hz : (F.D.Q false true).eval t = 0) :
    F.amount t * F.odd t * (t-F.A) = F.block t * (t-F.i) * F.J t := by
  have hp : 0 < F.X.coeff 4 := F.valid.lead _
  have he : 0 < F.E.coeff 4 := F.valid.top _ _
  have hl := sub_pos.mpr (ht.trans_lt (F.vh.trans (F.hj.trans F.jl)))
  have hn := sub_pos.mpr (ht.trans_lt (F.vh.trans F.hn))
  have hd := sub_pos.mpr (ht.trans_lt F.vd)
  unfold amount price amp J
  field_simp
  convert (F.raw_cost hz).symm using 1 <;> ac_rfl

theorem block_pos {t : ℝ} (h : F.s < t) : 0 < F.block t :=
  mul_pos (mul_pos (sub_pos.mpr (F.rs.trans h)) (sub_pos.mpr h))
    (sub_pos.mpr (F.αs.trans h))

theorem odd_pos' {t : ℝ} (h : F.s < t) : 0 < F.odd t :=
  mul_pos (mul_pos (F.rp.trans (F.rs.trans h)) (sub_pos.mpr (F.cs.trans h)))
    (sub_pos.mpr (F.ξs.trans h))

theorem left_price (u : Pin F.D 3 false) :
    F.gain * F.odd u.t < F.block u.t * F.J u.t := by
  have hu : F.s < u.t := u.left 3 (by decide) (by decide)
  have hi : u.t < F.i := u.before false false 1 (by decide) (by decide)
  have hv := hi.trans F.iv
  have h := F.balance hv.le (u.zero false true (by decide) (by decide))
  apply (mul_lt_mul_of_pos_right (F.price_gt hv) (F.odd_pos' hu)).trans
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hi.trans F.iA)).le
  have hh := mul_lt_mul_of_pos_left (sub_lt_sub_right F.iA u.t)
    (mul_pos (F.block_pos hu) (F.jp (hv.trans F.vd)))
  unfold amount at h
  linarith only [h,hh]

theorem right_price : F.block F.v * F.J F.v < F.gain * F.odd F.v := by
  have h := F.balance le_rfl (F.end3.zero false true (by decide) (by decide))
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr F.Av).le
  have hh := mul_lt_mul_of_pos_left (sub_lt_sub_left F.iA F.v)
    (mul_pos (F.block_pos F.sv) (F.jp F.vd))
  change F.gain * _ * _ = _ at h
  linarith only [h,hh]

end Frame

end
end SPR.N9.Fall

