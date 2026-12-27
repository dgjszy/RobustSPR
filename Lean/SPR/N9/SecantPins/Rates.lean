import SPR.N9.SecantPins.Sign

/-!
# Two logarithmic rates with the weak even polynomial absent
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def num (t : ℝ) := affine C t * lhs C t

def f (t : ℝ) :=
  (C.i-C.K)/affine C t +
    (left C.c t-right C.d t-right C.j t+Middle.slope (E C) t+
      (1/t+left C.ξ t-right C.N t))

def g (t : ℝ) :=
  2*(left C.a t+left C.b t-right C.p t-right C.q t)+
    (left C.α t-right C.Y t-right C.O t)

variable {C} {t : ℝ}

theorem affine_rate (ht : t ≤ C.v) :
    Rate t (affine C) ((C.i-C.K)/affine C t) := by
  unfold Rate
  rw [mul_div_cancel₀ _ (affine_pos ht).ne']
  convert! ((((hasDerivAt_id' t).sub_const C.u).mul_const (C.K-C.i)).const_sub
    ((C.K-C.u)*(C.v-C.i))) using 1
  ring

theorem num_rate (ht : t ∈ Icc C.u C.v) : Rate t (num C) (f C t) := by
  have hp := C.zero_u.trans_le ht.1
  have hc := (cu C).trans_le ht.1
  have hd := ht.2.trans_lt C.vd
  have hj := ht.2.trans_lt (vj C)
  have hξ := (ξu C).trans_le ht.1
  have hN := ht.2.trans_lt (vN C)
  have hw : Rate t (fun z => (E C).eval z) (Middle.slope (E C) t) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (Wpos ht).ne']
    exact (E C).hasDerivAt _
  have hl {a : ℝ} (h : t ≠ a) : Rate t (fun z => z-a) (1/(t-a)) := by
    unfold Rate
    rw [mul_one_div,div_self (sub_ne_zero.mpr h)]
    exact (hasDerivAt_id' t).sub_const a
  have hh : Rate t (fun z => z) (1/t) := by
    unfold Rate
    rw [mul_one_div,div_self hp.ne']
    exact hasDerivAt_id' _
  have hv := (Rate.constant C.lo).mul (((hl hc.ne').mul (hl hd.ne)).mul (hl hj.ne))
  have hH := (Rate.constant (C.lead false false)).mul
    ((hh.mul (hl hξ.ne')).mul (Rate.linear hN.ne))
  unfold num lhs Hbar
  simp_rw [C.low]
  convert (affine_rate ht.2).mul ((hv.mul hw).mul hH) using 1
  unfold f left right
  rw [← neg_sub t C.d,← neg_sub t C.j,← neg_sub t C.N]
  simp only [div_neg]
  ring

end
end SPR.N9.SecantPins
