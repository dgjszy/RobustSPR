import SPR.N9.Quartet.LowPrice

/-!
# An independent bound, uniform even when the mean exponent tends to four
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


open SPR.N8.Fourth (Rate)
open Filter Topology

def adjusted := (1 + 2 * I.q) * I.e - I.q + I.delta / L.m + L.m * I.e * I.q

theorem saved : I.delta * adjustment L < I.delta / L.m + L.m * I.e * I.q := by
  have hp := L.late L.vm
  have hm := L.mpos
  have hb := I.bp
  have hz := sub_pos.mpr I.pZ
  have hw := sub_pos.mpr I.Ωp
  have he : I.b L.p * I.e * I.q = 1 + L.W.coeff 4 := by
    unfold b e q
    field_simp
  have ht := L.allowance
  rw [←he] at ht
  unfold delta
  field_simp
  linarith only [ht]

theorem z_adjusted : ∃ a, HasDerivAt I.Zed a L.m ∧ a / I.b L.p < I.adjusted := by
  have hd : Rate L.m (fun t => L.W.eval t / L.U t) (adjustment L) :=
    divide (L.price L.mpos) ((rise (L.uv.trans L.vm)).mul (rise L.vm)) (L.late L.vm)
  unfold Rate at hd
  refine ⟨_,(I.b_initial.add hd).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds L.vm] with t h
    exact I.actual h
  rw [add_div,mul_div_cancel_left₀ _ I.bp.ne',mul_div_right_comm,div_div]
  change _ + I.delta * adjustment L < _
  unfold adjusted
  linarith only [I.saved]

end Plot

end
end SPR.N9.Quartet

