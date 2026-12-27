import SPR.N9.Terminal.Pinned

/-!
# Translate the actual ordinary widths at the same origin
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

open SPR.N8

def width (e : Bool) := taylor C.zero (C.D.W e)
def focus (e : Bool) := C.lead e e
def normWidth (e : Bool) := Polynomial.C (C.focus e)⁻¹ * C.width e

theorem coeffs (e : Bool) : Middle.Width (C.width e) :=
  Origin.moved_width C.pos
    ⟨natDegree_sub_le_of_le (C.ok.deg _ _) (C.ok.deg _ _),C.ok.widths _,C.ok.pos _⟩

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

theorem even : C.width true = C.F true - C.F false := by
  rw [width,Data.W,map_sub]
  rfl
theorem odd : C.width false = C.H true - C.H false := by
  rw [width,Data.W,map_sub]
  rfl

theorem oddEval (t : ℝ) :
    (C.normWidth false).eval t = cubic 0 C.ξ C.K t*(C.N-t) +
      (C.lead false true / C.focus false)*cubic C.ω C.η C.k t*(t-C.n) := by
  rw [normWidth,eval_mul,eval_C,C.odd,eval_sub,C.Hminus,C.Hplus]
  have hp := C.focus_pos false
  rw [show C.lead false false = C.focus false from rfl]
  unfold cubic
  field_simp
  ring

end Chart

end
end SPR.N9.Terminal
