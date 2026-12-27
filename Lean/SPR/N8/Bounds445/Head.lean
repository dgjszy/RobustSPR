import SPR.N8.Bounds445.Margin

/-!
# Bounds at the true third contact from both sides
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Early445

theorem head₀ (P : Profile) {x y : ℝ} (hx : x ≤ P.χ) (hy : y ≤ 1 - P.G.w)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) :
    (1 + x) * y ≤ (1 + P.χ) * (1 - P.G.w) / (1 - P.G.w + P.r) * (y + P.G.z * x) := by
  have hs := add_pos (sub_pos.mpr P.G.w1) P.rpos
  rw [← mul_div_right_comm, le_div_iff₀ hs, ← χz P]
  have he : 0 ≤ 1 - P.G.w - P.G.z := by linarith only [P.G.az, P.G.wa]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) hy') he,
    mul_nonneg (mul_nonneg (mul_nonneg hx' P.G.zp.le)
      (add_nonneg zero_le_one P.χp.le)) (sub_nonneg.mpr hy)]

theorem room₀ (G : Geometry) :
    G.q + G.m * Early445.shift G * (1 + (G.a - G.b) * ratio G) ≤ 1 - G.μ := by
  have hh := Early445.offset G
  rw [reduction] at hh
  linarith only [hh]

include h

theorem before : Lo b.before ((1 + P.χ) * (1 - P.G.w) / (1 - P.G.w + P.r)) := by
  have hp := div_pos (mul_pos (add_pos zero_lt_one P.χp) (sub_pos.mpr P.G.w1))
    (add_pos (sub_pos.mpr P.G.w1) P.rpos)
  exact lower ((Lo.one.add (Lo.self b.q)).mul (Lo.self _))
    ((Hi.self _).add (h.Z.mul (Hi.self b.q))) hp.le
    (head₀ _ h.q.le (h.w.comp P.G.w1.le).le (nn _) (nn _))

theorem after : Lo b.after
    (1 + (P.G.a - P.G.w) * Early445.shift P.G / Early445.width P.G.w P.G.t) :=
  Lo.one.add (((h.a.sub h.w P.G.wa.le).mul h.offset).div
    (mixHi h.w h.T P.G.w1.le (t1 _)) (width_pos P.G.wp P.G.w1 P.G.tpos))

theorem middle : Lo b.middle ((1 - P.G.μ) / P.G.b) := by
  refine ((h.mu.comp P.G.mu1.le).div h.B P.G.bp).best
    ((h.gr.add (((h.ml.mul h.offset).mul h.mult).div h.B P.G.bp)).to ?_)
  rw [le_div_iff₀ P.G.bp, add_mul, div_mul_cancel₀ _ P.G.bp.ne', mul_comm (ratio _), g₀]
  exact room₀ _

theorem rate : Lo b.rate (P.G.rate P.G.w) := by
  refine ((h.before.mul h.after).to (read P)).best ((Lo.one.add (h.gap.mul h.middle)).to ?_)
  rw [← mul_div_assoc, rate_b]
  exact P.G.rate_mono

theorem rho : Lo b.rho (P.G.i / P.G.b) :=
  (Lo.one.to ((one_le_div P.G.bp).mpr P.G.bi.le)).best (h.i.div h.B P.G.bp)

end Fits

end
end SPR.N8.Bounds445
