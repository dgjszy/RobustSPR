import SPR.N9.LongPair.Chart
import SPR.N9.Terminal.Widths

/-!
# Widths of the physical nonic and the surviving degree drop
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open SPR.N8 SPR.General.Loss

def width (e : Bool) := SPR.General.Loss.width C.box e
def focus (e : Bool) := C.lead e true
def normWidth (e : Bool) := Polynomial.C (C.focus e)⁻¹ * C.width e

theorem width_bound (e : Bool) : (C.width e).natDegree ≤ (if e then 3 else 4) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [width,width_coeff,dif_neg]
  cases e <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.toNat_false,
    Bool.toNat_true] at * <;> omega

theorem coeffs (e : Bool) : Middle.Width (C.width e) :=
  ⟨(C.width_bound e).trans (by cases e <;> decide),width_nonneg _ _,
    fun _ ht => width_pos C.R.ref _ ht⟩

theorem focus_pos (e : Bool) : 0 < C.focus e := C.lead_pos _ _

theorem normal (e : Bool) : Middle.Width (C.normWidth e) := by
  have hw := C.coeffs e
  have hp := inv_pos.mpr (C.focus_pos e)
  constructor
  · exact (natDegree_C_mul_le _ _).trans hw.degree
  · intro i
    rw [normWidth,coeff_C_mul]
    exact mul_nonneg hp.le (hw.coeff i)
  · intro t ht
    rw [normWidth,eval_mul,eval_C]
    exact mul_pos hp (hw.pos t ht)

theorem regular (e : Bool) :
    C.width e = Polynomial.C (C.focus e) * C.normWidth e := by
  rw [normWidth,← mul_assoc,← map_mul,mul_inv_cancel₀ (C.focus_pos e).ne',map_one,one_mul]

theorem odd_bound : (C.normWidth true).natDegree ≤ 3 :=
  (natDegree_C_mul_le _ _).trans (C.width_bound true)

theorem even : C.width false = C.F true - C.F false := rfl
theorem odd : C.width true = C.H true - C.H false := rfl

end Chart

end
end SPR.N9.LongPair
