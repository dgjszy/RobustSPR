import SPR.N9.Beam.Secant
import SPR.N9.Beam.Lift

/-!
# Projecting the price difference without changing the two readings
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


def radix := (P.L.c - P.L.r) / (P.L.s - P.L.r) * P.p * (P.L.ξ - P.L.r)

def readAt (x : ℝ) := (x - P.X) * (x - P.C) / (x - P.S) * val P.O P.D P.H P.K x

theorem radix_pos : 0 < P.radix :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr P.L.rc) (sub_pos.mpr P.L.rs))
    P.pp) (sub_pos.mpr P.L.rξ)

set_option maxHeartbeats 800000 in
-- Cancel all eight positive gaps before comparing the numerators.
theorem read (v : ℝ) (hs : P.L.s < v) (hb : v < P.L.B) :
    P.price P.L.B v = P.radix * P.readAt (P.loc v) := by
  have hr := P.L.rs.trans hs
  have h₀ := sub_pos.mpr P.L.ra
  have h₁ := P.L.ap
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr P.L.rc
  have h₄ := sub_pos.mpr P.L.rs
  have h₅ := sub_pos.mpr P.L.rξ
  have h₆ := P.pp
  have h₇ := sub_pos.mpr P.L.ah
  have h₈ := sub_pos.mpr (P.av.trans P.vB)
  have h₉ := sub_pos.mpr P.L.ad
  have h₁₀ := sub_pos.mpr hb
  have h₁₁ := sub_pos.mpr (hb.trans P.Bh)
  have h₁₂ := sub_pos.mpr hs
  have ho := (eq_div_iff (mul_pos h₁ h₂).ne').mpr (P.origin hr)
  have step {x : ℝ} (hx : P.L.r < x) :
      P.loc v - P.loc x = (v - x) * (P.L.a - P.L.r) / (P.p * (x - P.L.r) * (v - P.L.r)) := by
    rw [eq_div_iff (mul_pos (mul_pos h₆ (sub_pos.mpr hx)) h₂).ne']
    convert P.gap hx hr using 1
    ring
  rw [price,radix,readAt,X,C,S,val,H,K,D,step P.L.rξ,step P.L.rc,step P.L.rs,ho,
    mul_comm (P.inv P.L.d),mul_comm (P.inv P.L.h),mul_comm (P.inv P.L.B),
    P.inv_loc P.L.ad hr,P.inv_loc P.L.ah hr,P.inv_loc (P.av.trans P.vB) hr,
    fraction,ψ]
  field_simp

end View

end
end SPR.N9.Beam

