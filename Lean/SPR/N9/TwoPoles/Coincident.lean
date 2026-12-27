import SPR.N9.TwoPoles.Derivative

/-!
# The difference vanishes to second order when the roots meet
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

open Filter Topology

theorem jo : C.outside C.j := ⟨C.hj,C.jδ⟩
theorem νo : C.outside C.ν := ⟨C.hν,C.νN.trans C.Nδ⟩

theorem at_joint (he : C.j = C.ν) : HasDerivAt C.surplus 0 C.j := by
  let G (t : ℝ) :=
    t*((C.c-t)*(C.d-t)) * (C.gain false * ((C.η-t)*(C.β-t)))
  have eq : C.surplus = fun t => G t*(C.j-t)^2 := by
    ext t
    unfold surplus cubic G
    rw [he]
    ring
  have hd : DifferentiableAt ℝ G C.j := by unfold G; fun_prop
  rw [eq]
  simpa using! hd.hasDerivAt.mul (((hasDerivAt_id' C.j).const_sub C.j).pow 2)

theorem rise_j {L : Twin.Pair} (h : C.Fact L) :
    HasDerivAt (C.tiltPrice L) (2*((L.m-C.r)*(C.j-C.r)-L.val C.r)/(C.j-C.r)^3) C.j ∧
      0 < 2*((L.m-C.r)*(C.j-C.r)-L.val C.r)/(C.j-C.r)^3 := by
  have hj := sub_pos.mpr C.rj
  have hb := C.over_mean h
  refine ⟨?_, by have := sub_pos.mpr hb; positivity⟩
  convert! (L.deriv C.j).div
    (((hasDerivAt_id' C.j).sub_const C.r).pow 2) (sq_pos_of_pos hj).ne' using 1
  simp only [Pi.pow_apply,Twin.Pair.val,Twin.quad]
  field_simp
  ring

theorem coincident {L : Twin.Pair} (h : C.Fact L) (he : C.j = C.ν) :
    0 < C.changeRate C.j := by
  have hb := C.blade_pos C.hj
  have hd := C.blade_rate C.hj
  unfold Fourth.Rate at hd
  have hg := (C.change_rate C.jo).add ((C.at_joint he).div hd hb.ne')
  have e : C.surplus C.j = 0 := by simp [surplus]
  simp only [e,zero_mul,sub_zero,zero_div,add_zero] at hg
  have eq : (C.tiltPrice L) =ᶠ[𝓝 C.j] (fun t => C.evenQuote t + C.surplus t/C.blade t) := by
    filter_upwards [lt_mem_nhds C.hj] with t ht
    have hp := sub_pos.mpr (C.ry.trans (C.yh.trans ht))
    rw [tiltPrice,evenQuote,← add_div,C.odd_change h,div_eq_div_iff
      (sq_pos_of_pos hp).ne' (C.blade_pos ht).ne',blade]
    ring
  exact ((C.rise_j h).1.unique (hg.congr_of_eventuallyEq eq)) ▸ (C.rise_j h).2

end
end SPR.N9.Pole44.Chart
