import SPR.N9.Quartet.Displacement

/-!
# The same ordinary width pays for the derivative of the rising component
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


open SPR.N8.Tail56 (mean)
open SPR.N8.Fourth (Rate)
open Filter Topology

theorem b_initial : HasDerivAt I.b (I.b L.p * ((1 + 2 * I.q) * I.e - I.q)) L.m := by
  have h₁ : HasDerivAt (fun z => z - I.Ω) 1 L.m :=
    (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' L.m)
  have h₂ := (hasDerivAt_id' L.m).const_sub I.Z
  convert! (h₁.const_mul (1 + L.W.coeff 4)).mul h₂ using 1
  have h₀ := sub_pos.mpr I.pZ
  have h₃ := sub_pos.mpr I.Ωp
  unfold b q e
  field_simp
  rw [show L.p = L.m + 1 from L.step]
  ring

def adjustment (L : Frame) :=
  mean L.W L.m / L.m - (1 / (L.m - L.u) + 1 / (L.m - L.v))

theorem saving (L : Frame) [L.Active] : adjustment L < -L.K / L.m := by
  have h₁ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.uv.trans L.vm)) (sub_lt_self L.m L.up)
  have h₂ := one_div_lt_one_div_of_lt (sub_pos.mpr L.vm) (sub_lt_self L.m L.vpos)
  unfold adjustment Frame.K Frame.degreeMean
  linarith only [h₁,h₂,show -(2 - mean L.W L.m) / L.m =
    mean L.W L.m / L.m - 2 * (1 / L.m) by ring]

theorem z_rate : ∃ a, HasDerivAt I.Zed a L.m ∧ a / I.b L.p < I.price := by
  have hd : Rate L.m (fun t => L.W.eval t / L.U t) (adjustment L) :=
    divide (L.price L.mpos) ((rise (L.uv.trans L.vm)).mul (rise L.vm)) (L.late L.vm)
  unfold Rate at hd
  refine ⟨_,(I.b_initial.add hd).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds L.vm] with t h
    exact I.actual h
  rw [add_div,mul_div_cancel_left₀ _ I.bp.ne',mul_div_right_comm,div_div]
  change _ + I.delta * adjustment L < _
  unfold price
  linarith only [mul_lt_mul_of_pos_left (saving L) I.dp,
    show I.delta * (-L.K / L.m) = -(L.K * I.delta / L.m) by ring]

end Plot

end
end SPR.N9.Quartet
