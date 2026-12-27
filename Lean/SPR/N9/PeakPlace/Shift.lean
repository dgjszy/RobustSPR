import SPR.N9.PeakPlace.Distance

/-!
# Changing the reference by a linear factor at the maximum
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

open Filter Topology

theorem subtract_ref {t a b l₀ x y : ℝ} {f g : ℝ → ℝ}
    (h : Relative t a b f x y)
    (hg : Relative t a b g (g t * (-l₀)) (g t * 0))
    (hp : 0 < g t) (hs : ∀ᶠ z in 𝓝 t, 0 < g z)
    (hm : IsLocalMax (fun z => f z/g z) t) : x + l₀*f t = 0 ∧ y ≤ 0 := by
  let c := f t/g t
  have hc : c*g t = f t := div_mul_cancel₀ _ hp.ne'
  have hd : Relative t a b (fun z => c*g z) (c*(g t*(-l₀))) (c*(g t*0)) := by
    have hj := Jet.mul (show Jet (fun _ : ℝ => c) 0 0 from
      ⟨fun _ => 0,continuous_const,fun _ => by ring⟩) hg
    unfold Relative
    convert hj using 1 <;> ring
  have hh := h.sub hd
  simp only [Relative,mul_zero,add_zero,← mul_assoc,hc,sub_self,sub_zero,mul_neg,
    sub_neg_eq_add] at hh
  have h₁ : Tendsto (fun z : ℝ => t+t*z) (𝓝 0) (𝓝 t) :=
    by simpa using (show Continuous (fun z : ℝ => t+t*z) by fun_prop).tendsto 0
  have h₂ := hh.maximum (by
    filter_upwards [h₁.eventually (hm.and hs)] with z hz
    simp only [mul_zero,add_zero,hc,sub_self,sub_nonpos]
    exact (div_le_iff₀ hz.2).mp hz.1)
  exact ⟨by linarith only [h₂.1],by simpa only [h₂.1,mul_zero,add_zero] using h₂.2⟩

namespace Place
variable (P : Place)

theorem residual : Log P.t P.L.val (2*P.α) (4*P.α^2-2*P.β) := by
  refine ⟨fun _ => 0,continuous_const,fun _ => ?_⟩
  dsimp only
  have := P.lp
  rw [α,β]
  field_simp
  unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
  ring

theorem final_line {a : ℝ} (h : P.t < a) :
    Log P.t (fun x => a-x) (-P.v a) (P.v a ^ 2) := by
  have hh := (Log.line h.ne').times (-1)
  rw [show (fun x => -1*(x-a)) = (fun x => a-x) by funext; ring,
    ← neg_sub a P.t, div_neg,neg_sq] at hh
  exact hh

theorem reference :
    Relative P.t P.model.first P.model.second P.ref
      (P.ref P.t * (-P.model.l)) (P.ref P.t * 0) := by
  have h := (((Log.power P.tp 4).mul (Log.line P.ct.ne)).mul (Log.line P.dt.ne)).mul
    (P.final_line P.tl)
  apply Relative.of_log h
  · change _ - (4+P.u P.c+P.u P.d) = -P.v P.l
    unfold u; ring
  · change (-P.v P.l)^2-(_-(4+P.u P.c^2+P.u P.d^2)) = 0
    unfold u; ring

end Place
end
end SPR.N9.PeakPlace
