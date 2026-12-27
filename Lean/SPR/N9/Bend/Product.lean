import SPR.N9.Bend.Pair

/-!
# Two readings and the exact signed product of the eight roots
-/

namespace SPR.N9.Bend

noncomputable section


open SplitGain Normal

namespace Pair

variable (P : Pair)


theorem nonzero : P.L.X.eval P.L.a * P.L.F₁.eval P.L.a ≠ 0 := by
  apply mul_ne_zero
  · rw [P.L.weakX]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr P.L.ra.ne')
      (sub_ne_zero.mpr P.L.as.ne)) (sub_ne_zero.mpr P.L.ah.ne')) (sub_ne_zero.mpr P.L.al.ne')
  rw [P.L.readF₁]
  exact mul_ne_zero P.L.μp.ne' (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr P.L.aρ.ne) (sub_ne_zero.mpr P.L.aπ.ne))
      (sub_ne_zero.mpr (P.ab.trans P.bγ).ne')) (sub_ne_zero.mpr (P.ab.trans P.bδ).ne'))

theorem product :
    P.A P.L.s * P.A P.L.π*
      (P.A P.L.r * P.A P.L.h * P.A P.L.l * P.A P.L.γ * P.A P.L.δ * (-P.A P.L.ρ)) =
    P.A P.L.c*
      (P.A 0 * P.A P.L.d * P.A P.L.j * P.A P.L.B * P.A P.L.L₃ * (-P.A P.L.η))*
      (P.A P.L.z * P.A P.L.o) := by
  have hx : P.L.X.eval P.b = P.L.X.eval P.L.a *
      (P.A P.L.r * P.A P.L.s * P.A P.L.h * P.A P.L.l) := by
    rw [Frame.X,P.L.ok.weak_eval,P.L.ok.weak_eval]
    exact P.four _ P.L.ra.ne' P.L.as.ne P.L.ah.ne P.L.al.ne
  have hc : P.L.C.eval P.b = P.L.C.eval P.L.a *
      (P.A P.L.c * P.A P.L.d * P.A P.L.j * P.A P.L.z) := by
    rw [Frame.C,P.L.ok.weak_eval,P.L.ok.weak_eval]
    exact P.four _ P.L.ac.ne P.L.ad.ne P.L.aj.ne P.L.az.ne
  have he : P.L.F₁.eval P.b = P.L.F₁.eval P.L.a *
      (P.A P.L.ρ * P.A P.L.π * P.A P.L.γ * P.A P.L.δ) := by
    rw [Frame.F₁,P.L.ok.edge_eval,P.L.ok.edge_eval]
    exact P.four _ P.L.aρ.ne P.L.aπ.ne (P.ab.trans P.bγ).ne (P.ab.trans P.bδ).ne
  have hf : P.L.H.eval P.b = P.L.H.eval P.L.a *
      (P.A P.L.η * P.A P.L.B * P.A P.L.L₃ * P.A P.L.o) := by
    rw [Frame.H,P.L.ok.edge_eval,P.L.ok.edge_eval]
    exact P.four _ P.L.aη.ne (P.ab.trans P.bB).ne (P.ab.trans P.bL₃).ne (P.ab.trans P.bo).ne
  have h₀ : P.b = P.L.a * P.A 0 := by simpa only [sub_zero] using P.line P.L.ap.ne'
  have h₁ := P.L.first.zero true false (by decide) (by decide)
  have h₂ := P.second.zero true false (by decide) (by decide)
  rw [P.L.sheet] at h₁ h₂
  change P.L.X.eval P.b * P.L.F₁.eval P.b + P.b * P.L.C.eval P.b * P.L.H.eval P.b = 0 at h₂
  rw [hx,hc,he,hf] at h₂
  nth_rw 1 [h₀] at h₂
  apply mul_left_cancel₀ P.nonzero
  conv_rhs => rw [eq_neg_of_add_eq_zero_left h₁]
  linarith only [h₂]

end Pair

end
end SPR.N9.Bend

