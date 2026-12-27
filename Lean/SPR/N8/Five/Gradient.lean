import SPR.N8.Five.TouchSlope
import SPR.N8.Five.Divide
import SPR.N8.Five.StrictOrder
import SPR.N8.Five.Velocity
import SPR.N8.Five.Cubic

/-!
# Strict comparison of derivatives on any common cubic divisor
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Data

variable (B : Data)

open Interp

/-- The actual width E can be a quartic. F is the auxiliary cubic width
used to compare the two slopes. -/
theorem gradient (h : Touch B false) {F : ℝ[X]} (w : Width F)
    (d : F.natDegree ≤ 3) {f : ℝ → ℝ} {a b : ℝ}
    (he : ∀ z, B.y < z → divisor B F z * f z = -(B.δ * B.X z * B.E.eval z))
    (ha : HasDerivAt f a B.m) (hb : HasDerivAt f b B.p) : a < b := by
  have hm : 0 < B.H.eval B.m ∧ B.S B.L B.m+B.δ*B.X B.m*B.E.eval B.m = 0 := h
  obtain ⟨I⟩ := B.interp
  obtain ⟨P⟩ := I.projection
  obtain ⟨C,⟨R⟩,hc⟩ := P.cubic
  obtain ⟨u,v,hu,hv,hl⟩ := order (I.gain w d) (I.extra w d R)
    (mul_comm (B.p-I.Ω) I.ζ) I.Aa I.zp I.Za (I.bound hm.1) (I.simple _) (I.speed hm.1)
  have hw (z : ℝ) (hz : B.y < z) : 0 < divisor B F z := by
    have ht := B.vy.trans hz
    exact mul_pos (mul_pos (sub_pos.mpr (B.ra.trans (B.av.trans ht)))
      (sub_pos.mpr (B.sv.trans ht))) (w.pos _ (B.ypos.trans hz))
  have hl₁ := B.slope_eq B.ym hu ha hw (fun _ => I.first w) he B.left hm.2
  have hl₂ := B.slope_eq B.yp hv hb hw (fun _ => I.secondReading w hc) he B.right B.end_at
  exact hl₁ ▸ hl₂ ▸ hl

end Data

end
end SPR.N8.Five
