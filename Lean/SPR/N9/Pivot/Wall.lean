import SPR.N8.Central.Price

/-!
# One comparison at the actual inner root
-/

namespace SPR.N9.Pivot

noncomputable section


open SPR.N8.Central

variable (A : Layout)

def bill := A.deposit A.p A.i
def value := A.part A.p A.i
def base := A.e*A.p*A.s/A.u
def wall (t : ℝ) := (t-A.e)*(t-A.p)*(t-A.s)/(t-A.u)
def fee := A.i - A.u + 2*(A.d - A.v)
def discount (t : ℝ) := (t-A.i)/(t-A.u)*((t-A.d)/(t-A.v))^2
def floor (t : ℝ) := t-A.d+(wall A A.d-base A)/A.d+base A/t

theorem es : A.e < A.s := A.ea.trans (A.ab.trans A.bs)
theorem pu : A.p < A.u := A.pe.trans_lt (A.ea.trans A.au)
theorem eu : A.e < A.u := A.ea.trans A.au

theorem base_pos : 0 < base A := div_pos (mul_pos (mul_pos A.ep A.pp) A.sp) A.up

theorem base_lt : base A < A.u^2 := by
  rw [base,div_lt_iff₀ A.up,sq]
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (eu A) (pu A).le A.pp A.up.le)
    A.su.le A.sp (mul_pos A.up A.up).le

theorem bill_eq :
    bill A - base A = base A / A.u^2 * (A.u*A.i*A.d^2/A.v^2-A.u^2) := by
  have hu := A.up
  have hv := A.vp
  unfold bill Layout.deposit base
  field_simp

theorem factor_pos : 0 < A.u*A.i*A.d^2/A.v^2-A.u^2 := by
  rw [sub_pos,lt_div_iff₀ (sq_pos_of_pos A.vp),sq A.u]
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (mul_lt_mul_of_pos_left A.ui A.up)
    (pow_le_pow_left₀ A.vp.le A.vd.le 2) (sq_pos_of_pos A.vp)
    (mul_pos A.up (A.up.trans A.ui)).le

theorem base_le : base A ≤ bill A := by
  rw [← sub_nonneg,bill_eq]
  exact (mul_pos (div_pos (base_pos A) (sq_pos_of_pos A.up)) (factor_pos A)).le

theorem expense : (bill A - base A)/A.d ≤ fee A := by
  have hu := A.up
  have hv := A.vp
  have hi := hu.trans A.ui
  have hd := A.dp
  have hvd := sub_pos.mpr A.vd
  have hui := sub_pos.mpr A.ui
  have ht : A.u*A.i/A.v^2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hv)).mpr (by rw [sq]; exact mul_le_mul A.uv.le A.iv.le hi.le hv.le)
  have hh : A.u^2/(A.v*A.d) ≤ 1 :=
    (div_le_one (mul_pos hv hd)).mpr (by rw [sq]; exact mul_le_mul A.uv.le A.ud.le hu.le hv.le)
  have ha := (div_le_one hv).mpr A.uv.le
  rw [bill_eq]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left (factor_pos A).le
    ((div_le_one (sq_pos_of_pos hu)).mpr (base_lt A).le)) hd.le) ?_
  calc
    _ = A.u*A.i/A.v^2*(A.d-A.v)+A.u/A.v*(A.i-A.u)+
        A.u^2/(A.v*A.d)*(A.d-A.v) := by field_simp; ring
    _ ≤ fee A := by
      unfold fee
      linarith only [mul_le_mul_of_nonneg_right ht hvd.le,
        mul_le_mul_of_nonneg_right hh hvd.le,mul_le_mul_of_nonneg_right ha hui.le]

end
end SPR.N9.Pivot

