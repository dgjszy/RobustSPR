import SPR.N8.Bounds445.Start
import SPR.N8.Bounds445.Poles

/-!
# Bounds for r, χ and z from the same chord
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Window445

theorem atten (V : Conditions P) :
    ε * P.r * Chord445.span P.G ≤ 1 := by
  linarith only [V.limit, mul_pos P.G.zp (Chord445.spanp P.G)]

theorem direct (V : Conditions P) {x : ℝ} (hx : P.χ ≤ x) :
    P.r * (Chord445.span P.G*(1+ε*x)) ≤ x := by
  have he := mul_le_mul_of_nonneg_left V.limit P.χp.le
  have hg := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (atten V))
  linarith only [he,hg,congrArg (fun t => t * Chord445.span P.G) (χz P)]

include h

theorem span : Lo b.span (Chord445.span P.G) := by
  have hd := atPole h.w h.T P.G.w1.le P.G.wp P.G.dp
  have hy := atPole h.w h.J P.G.w1.le P.G.wp P.G.yp
  exact (hd.add hy).add (((h.a.sub h.w P.G.wa.le).mul hd).mul hy)

theorem zTop (V : Conditions P) : Hi b.zTop P.G.z := by
  refine h.Z.best ((Hi.one.cross (h.span.mul (Lo.one.add (keep₁.mul h.q)))
    P.G.zp.le (z1 _) ?_).best ((Hi.one.sub (h.span.mul (keep₁.mul h.r))
      ((mul_comm _ _).le.trans (atten V))).cross h.span P.G.zp.le (z1 _) ?_))
  · linarith only [V.limit,congrArg (fun t => ε*t*Chord445.span P.G) (χz P)]
  · linarith only [V.limit]

theorem rCut₁ (V : Conditions P) : Hi b.rCut₁ P.r :=
  upper (Hi.self b.Q) (h.span.mul (Lo.one.add (keep₁.mul (Lo.self b.Q)))) h.R
    (direct V h.Q.le)

theorem unused (V : Conditions P) : Hi (unit-down b.span b.z) (1-Chord445.span P.G*P.G.z) :=
  (h.span.mul h.z).comp (by
    linarith only [V.limit,mul_pos (mul_pos εp P.rpos) (Chord445.spanp P.G)])

theorem rCut₂ (V : Conditions P) : Hi b.rCut₂ P.r :=
  upper (h.unused V) (keep₁.mul h.span) h.R (by linarith only [V.limit])

theorem qCut (V : Conditions P) : Hi b.qCut P.χ := by
  apply upper (h.unused V) (keep₁.mul (h.span.mul h.z)) h.Q
  linarith only [V.limit,congrArg (fun t => ε*t*Chord445.span P.G) (χz P)]

end Fits

end
end SPR.N8.Bounds445
