import SPR.N9.RootMean.Physical

/-!
# Extrapolating the actual lower quadratic beyond the second weak root

The coefficients on the two earlier readings have opposite signs.
The coefficient on the leading ratio is nonnegative, even at s.
-/
namespace SPR.N9.Beyond
noncomputable section
open SPR.N8

def allowed (r s t a b : ℝ) :=
  (t - r) * b - (t - s) * a + (s - r) * ((t - r) * (t - s))

theorem exact_value (N : Twin.Pair) (r s t k : ℝ) :
    (s - r) * (k * N.val t) =
      (t - r) * (k * N.val s) - (t - s) * (k * N.val r) +
      (s - r) * ((t - r) * (t - s)) * k := by
  unfold Twin.Pair.val Twin.quad
  ring

theorem extend {r s t a b k : ℝ} (N : Twin.Pair)
    (hr : r < s) (hs : s ≤ t) (hk : k ≤ 1)
    (ha : a ≤ k * N.val r) (hb : k * N.val s < b) :
    (s - r) * (k * N.val t) < allowed r s t a b := by
  have hv := sub_pos.mpr (hr.trans_le hs)
  have hu := sub_nonneg.mpr hs
  have hn := mul_nonneg (sub_pos.mpr hr).le (mul_nonneg hv.le hu)
  rw [exact_value,allowed]
  exact add_lt_add_of_lt_of_le
    ((sub_lt_sub_right (mul_lt_mul_of_pos_left hb hv) _).trans_le
      (sub_le_sub_left (mul_le_mul_of_nonneg_left ha hu) _))
    (mul_le_of_le_one_right hn hk)

end
end SPR.N9.Beyond

namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 Beyond Real
variable (C : Chart)

def beyondPrice (hs : C.row = 6) (L : Twin.Pair) (t : ℝ) :=
  let D := C.capture hs L
  allowed C.r C.s t (C.price4 C.r D.entryA (C.mean4 C.r) ^ 2)
    (C.price4 C.s D.entry (C.mean4 C.s) ^ 2)

theorem beyond (hs : C.row = 6) {L N : Twin.Pair} (h : (C.capture hs L).Live)
    (hn : C.Fact N) {t : ℝ} (ht : C.s ≤ t) :
    (C.s - C.r) * ((C.capture hs L).shiftedLead * N.val t) < C.beyondPrice hs L t := by
  let D := C.capture hs L
  have hr : C.fiveLayout.X C.r = 0 := by
    change (C.r-C.r)*(C.s-C.r)*(C.h-C.r)*(C.l-C.r) = 0
    simp
  have hh : C.fiveLayout.X C.s = 0 := by
    change (C.r-C.s)*(C.s-C.s)*(C.h-C.s)*(C.l-C.s) = 0
    simp
  have hp : 0 < D.shiftedLead := div_pos (C.gp true) (C.gp false)
  have hd := C.rs.trans C.sd
  apply Beyond.extend N C.rs ht (C.single_matches hs L).cap
  · rw [← sq_sqrt (mul_pos hp (C.initial_pos hn)).le,← h.pay_a,
      C.paid4 hs L hn C.τr hd hr C.first_weight (C.initial_pos hn)]
    apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (sqrt_nonneg _) (sq_nonneg _))
      (C.span_pos hd).le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (D.cash_falls D.ra (D.ab'.trans D.bd')) C.first_weight.le))
      (sq_nonneg _)) (C.span_pos hd).le
  · have he : D.cash C.s < D.cash D.b := by
      obtain ⟨u, hu, hm⟩ := exists_between D.sd
      exact D.strict_cash (D.bc.trans D.cs) hu hm
    rw [← sq_sqrt (mul_pos hp (C.Lpos hn)).le,Twelve.Frame.entry,← h.pay_b]
    apply pow_lt_pow_left₀ _ (sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [C.paid4 hs L hn (C.τr.trans C.rs) C.sd hh C.next_weight (C.Lpos hn)]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (sqrt_lt_sqrt (mul_pos (D.cash_pos D.sd) C.next_weight).le
        (mul_lt_mul_of_pos_right he C.next_weight)) (pow_pos (C.mean_pos C.sd) 2))
      (C.span_pos C.sd)

end
end SPR.N9.Pole44.Chart
