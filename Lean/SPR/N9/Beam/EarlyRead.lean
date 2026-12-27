import SPR.N9.Beam.EarlyJet

/-!
# Both weak and both physical factors in the early chart
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem Bγ : P.L.B < P.L.γ := P.Bh.trans P.hγ
theorem L₃δ : P.L.L₃ < P.L.δ := P.L.ok.bands true false false true 2 3 (by decide)
theorem δo : P.L.δ < P.L.o := P.L.ok.bands false true true false 3 3 (by decide)
theorem aB : P.L.a < P.L.B := P.av.trans P.vB
theorem aγ : P.L.a < P.L.γ := P.aB.trans P.Bγ
theorem aL₃ : P.L.a < P.L.L₃ := P.aγ.trans P.L.γL₃
theorem aδ : P.L.a < P.L.δ := P.aL₃.trans P.L₃δ
theorem ao : P.L.a < P.L.o := P.aδ.trans P.δo

theorem earlyC :
    Jet P.earlyAxis 4 (fun t => P.L.C.eval t)
      (P.A P.L.c * P.A P.L.d * P.A P.L.j * P.A P.L.z)
      (-P.I P.L.c + -P.I P.L.d + -P.I P.L.j + -P.I P.L.z) := by
  have he : (fun t => P.L.C.eval t) =
      fun t => 1 * ((t - P.L.c) * (t - P.L.d) * (t - P.L.j) * (t - P.L.z)) := by
    funext t
    rw [Frame.C,P.L.ok.weak_eval,P.L.weak]
    rfl
  rw [he]
  exact P.earlyQuad 1 P.L.ac.ne P.L.ad.ne P.L.aj.ne P.L.az.ne

theorem earlyF :
    Jet P.earlyAxis 4 (fun t => P.L.F₁.eval t)
      (P.A P.L.ρ * P.A P.L.π * P.A P.L.γ * P.A P.L.δ)
      (-P.I P.L.ρ + -P.I P.L.π + -P.I P.L.γ + -P.I P.L.δ) := by
  have he : (fun t => P.L.F₁.eval t) =
      fun t => P.L.μ * ((t - P.L.ρ) * (t - P.L.π) * (t - P.L.γ) * (t - P.L.δ)) := by
    funext t
    exact P.L.ok.edge_eval false true t
  rw [he]
  exact P.earlyQuad _ P.L.aρ.ne P.L.aπ.ne P.aγ.ne P.aδ.ne

theorem earlyH :
    Jet P.earlyAxis 4 (fun t => P.L.H.eval t)
      (P.A P.L.η * P.A P.L.B * P.A P.L.L₃ * P.A P.L.o)
      (-P.I P.L.η + -P.I P.L.B + -P.I P.L.L₃ + -P.I P.L.o) := by
  have he : (fun t => P.L.H.eval t) =
      fun t => P.L.H.coeff 4 * ((t - P.L.η) * (t - P.L.B) * (t - P.L.L₃) * (t - P.L.o)) := by
    funext t
    exact P.L.ok.edge_eval true false t
  rw [he]
  exact P.earlyQuad _ P.L.aη.ne P.aB.ne P.aL₃.ne P.ao.ne

theorem earlyId :
    Jet P.earlyAxis 1 (fun t => t) (P.A 0) (-P.I 0) := by
  simpa only [sub_zero] using P.earlyLine P.L.ap.ne'

end View

end
end SPR.N9.Beam

