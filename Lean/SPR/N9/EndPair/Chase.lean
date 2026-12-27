import SPR.N9.EndPair.Beyond

/-!
# Read a positive residual slope at its own zero
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

theorem nz : C.N < C.z := C.Nδ.trans (C.δO.trans C.Oz)

theorem overtake (h : 0 < C.rem.coeff 1) :
    0 < C.newJ.eval C.far + (C.F true).eval C.far*(C.H false).eval C.far := by
  have hz := C.beyond h
  have hn := C.nz.trans hz
  have hp := (C.wp 8 (by decide) le_rfl).trans hz
  have hv : 0 < C.Vw.eval C.far := by
    rw [Vw,eval_mul,eval_X]
    exact mul_pos hp (C.weak_pos true hz)
  have hf := C.far_vanish h
  simp only [C.cross,C.corner,eval_add,eval_mul] at hf
  have hl := C.nonneg false false hp
  rw [C.corner,eval_add,eval_mul,eval_mul] at hl
  exact TwinSlide.overtake (C.F_low (C.Oz.trans hz)) (C.wide false hp)
    (C.H_low hn) (C.wide true hp) hv hl hf

theorem chase (h : 0 < C.rem.coeff 1) :
    C.μ/C.θ*((C.far-C.η)*(C.far-C.B)*(C.far-C.L))*(C.far-C.ρ) <
      C.move.k*((C.far-C.ξ)*(C.far-C.K)*(C.far-C.N)*(C.far-C.farPole))*(C.far-C.start) := by
  have he := C.overtake h
  rw [C.new_value,F,C.edge_eval false true (Or.inl rfl),C.cubic_at] at he
  change C.μ/C.θ * _ * _ < _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ C.θp]
  let t := C.far
  have hd := C.δO.trans (C.Oz.trans (C.beyond h))
  have hg := C.γN.trans (C.Nδ.trans hd)
  have hp := C.πi.trans (C.iY.trans (C.Yγ.trans hg))
  apply lt_of_mul_lt_mul_left _ (mul_pos C.κp (mul_pos
    (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hg)) (sub_pos.mpr hd))).le
  change 0 < C.move.k*((t-C.start)*(t-C.farPole))*
    (C.κ*C.θ*((t-C.π)*(t-C.γ)*(t-C.δ)*((t-C.ξ)*(t-C.K)*(t-C.N)))) +
    C.κ*((t-C.ρ)*(t-C.π)*(t-C.γ)*(t-C.δ))*
    (-C.μ*((t-C.η)*(t-C.B)*(t-C.L))) at he
  unfold t at he
  linarith only [he]

end
end SPR.N9.EndPair.Chart
