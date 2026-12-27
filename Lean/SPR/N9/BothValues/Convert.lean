import SPR.N9.Pencil.Width
import SPR.N9.SecantPins.Full

/-!
# A finite displacement between the two middle contacts
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


abbrev l (t : ℝ) := grow C t C.u
abbrev r (t : ℝ) := fall C t C.u

theorem lp {t : ℝ} (ht : t < C.u) : 0 < l C t := by
  apply pos_of_mul_pos_left _ (sub_pos.mpr (ht.trans C.uv)).le
  rw [l,grow_eq C (ht.trans C.uv)]
  exact sub_pos.mpr ht

theorem rp {t : ℝ} (ht : C.v < t) : 0 < r C t := by
  have h := mul_neg_of_neg_of_pos (sub_neg.mpr C.uv) (right_pos ht)
  exact sub_pos.mpr (h.trans zero_lt_one)

theorem earlier {s t : ℝ} (hst : s < t) (ht : t < C.u) :
    l C t < l C s :=
  add_lt_add_right (mul_lt_mul_of_neg_left (lt_left hst (ht.trans C.uv))
    (sub_neg.mpr C.uv)) _

theorem later {s t : ℝ} (hs : C.v < s) (hst : s < t) :
    r C t < r C s :=
  sub_lt_sub_left (mul_lt_mul_of_neg_left (one_div_lt_one_div_of_lt
    (sub_pos.mpr hs) (sub_lt_sub_right hst _)) (sub_neg.mpr C.uv)) _

theorem l_zero : l C 0 = C.u/C.v := by
  have h := grow_eq C C.zero_v C.u
  rw [sub_zero,sub_zero] at h
  exact (eq_div_iff C.zero_v.ne').mpr h

theorem quartic : (E C).eval C.v * (l C 0)^4 ≤ (E C).eval C.u := by
  have hw := (source C).good
  have hh := Pencil.width_decreasing (E C) hw.degree hw.coeff C.zero_u C.uv.le
  rw [div_le_div_iff₀ (pow_pos C.zero_v _) (pow_pos C.zero_u _)] at hh
  rw [l_zero,div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos C.zero_v _)]
  exact hh

theorem rising :
    lhs C C.u * rhs C C.v < lhs C C.v * rhs C C.u := by
  have h₁ := lhs_pos (C := C) (Set.left_mem_Icc.mpr C.uv.le)
  have h₂ := rhs_pos (C := C) (Set.right_mem_Icc.mpr C.uv.le)
  have ha : affine C C.v < affine C C.u := by
    unfold affine
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right (sub_lt_sub_right C.uv _)
      (sub_pos.mpr C.iK)) _
  apply lt_of_mul_lt_mul_left _ (affine_pos (C := C) le_rfl).le
  linarith only [mul_lt_mul_of_pos_right ha (mul_pos h₁ h₂),
    congrArg (fun z => z * rhs C C.v) (at_u C),
    congrArg (fun z => z * rhs C C.u) (at_v C)]

end
end SPR.N9.BothValues
