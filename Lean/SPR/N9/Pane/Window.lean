import SPR.N9.Pane.Theta
import SPR.N9.Pane.Fee
import SPR.N9.Pane.Radical

/-!
# A single cubic estimate for every dyadic sample
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem rootBound (a : ℕ) (hp : 0 < val a) (hu : val a < 1) :
    Lo (Cell.cube (r.rad a)) (rhs G.v (G.P σ) (val a)) := by
  have ht := (mul_lt_of_lt_one_left G.tpos hu).trans (G.tj.trans G.J1)
  have hv := (mul_lt_of_lt_one_left G.vp hu).trans (G.vk.trans G.kl)
  have h₁ := Lo.one.add (((Lo.self a).mul h.d).div (h.M.mul h.F) (mul_pos G.mp G.Fp))
  have h₂ := (h.theta.mul h₁).mul ((Hi.self a).comp hu.le)
  have h₃ := h₂.mul (fifth_le (((Hi.self a).mul h.T).comp ht.le))
  have h₄ := (h₃.mul (factor_le ((Lo.self a).mul h.v) hv)).times 27
  obtain ⟨hl,hr⟩ := h.window (val a) hp hu
  apply sharp hl
  refine h₄.le.trans_lt ?_
  rw [Nat.cast_ofNat,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀
    (mul_pos (by norm_num : (0:ℝ)<4) (sub_pos.mpr hv))]
  linarith only [hr]

end Fits
end
end SPR.N9.Pane
