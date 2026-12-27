import SPR.N9.Opposed.System

/-!
# Bounds on the two early powers at a common derivative
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Ends

variable {h : Window} (e : Ends h) {w : Weights}


theorem Tr : h.T < e.r := h.TA.trans e.Ar
theorem Ta : h.T < e.a := (e.Tr.trans e.rC).trans e.Ca
theorem ra : e.r < e.a := e.rC.trans e.Ca
theorem at' : e.a < 1 := e.aq.trans (e.qs.trans e.st)
theorem ap : 0 < e.a := h.tp.trans e.Ta
theorem mp : 0 < e.m := h.pp.trans e.pm
theorem Hp : 0 < e.H := e.mp.trans e.mH
theorem Yp : 0 < e.Y := add_pos e.Hp e.Lp
theorem Lm : e.L < e.m := e.LP.trans e.pm
theorem pm' : h.p < e.H := e.pm.trans e.mH

theorem linear : 3*e.a-1 < e.γ 1 := by
  simp only [γ,pow_one]
  linarith only [e.ra,e.aq,e.st,e.νp]

theorem quadratic (hd : w.first h.T + e.δ = e.γ 1) :
    3*e.a*(e.a-h.T)-1+h.T-h.T^2/4+e.δ*h.T ≤ e.γ 2 - w.first h.T*h.T := by
  have hu := e.qs.trans e.st
  have hp := h.tp.trans e.Tr
  have h₀ := mul_pos (sub_pos.mpr e.ra) (add_pos hp (sub_pos.mpr e.Ta))
  have h₁ := mul_pos (sub_pos.mpr e.aq) (add_pos (e.ap.trans e.aq) (sub_pos.mpr e.Ta))
  have h₂ := mul_pos (sub_pos.mpr e.st) (add_pos one_pos
    (sub_pos.mpr (e.Ta.trans (e.aq.trans e.qs))))
  simp only [γ,pow_one] at hd ⊢
  linarith only [h₀,h₁,h₂,sq_nonneg (2*e.ν-h.T),congrArg (fun x ↦ x*h.T) hd]

theorem quadratic' (hd : w.first h.T + e.δ = e.γ 1) {d : ℝ}
    (hl : d ≤ e.δ) (hu : d ≤ 1) (ha : 4 / 5 < e.a) :
    -1+e.a-e.a^2/4+d*e.a < e.γ 2 - w.first h.T*h.T := by
  have hi := mul_pos (sub_pos.mpr e.Ta) (show 0 < 3*e.a-1-d by linarith only [ha,hu])
  linarith only [e.quadratic hd,mul_nonneg (sub_nonneg.mpr hl) h.tp.le,hi,
    mul_pos (sub_pos.mpr e.Ta) (add_pos e.ap h.tp)]

end Ends

end
end SPR.N9.Opposed

