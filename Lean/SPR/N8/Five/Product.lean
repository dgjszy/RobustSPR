import SPR.N8.Five.Pole
import SPR.N8.Five.PairGain
import SPR.N8.Five.WidthGain
import SPR.N8.Five.Radius

/-!
# The common positive factor in the two divided spectra
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

def M (t : ℝ) := frac I.β B.u t^2*frac B.r B.v t*frac B.s B.v t

def G (F : ℝ[X]) (t : ℝ) :=
  pairDiv B.L t * cubicDiv F t * frac 0 B.τ t ^ 2 * I.M t

theorem mainFactor : Gain B.m B.p (χ B) (B.p - I.Ω) I.M := by
  have a := fraction B.xm B.mp I.kp I.bu.le B.ux.le
  have b := fraction B.xm B.mp I.kp (B.ra.trans B.av).le B.vx.le
  have c := fraction B.xm B.mp I.kp B.sv.le B.vx.le
  exact ((a.sq I.kp).mul b I.kp).mul c I.kp

include I in
theorem radius : B.L.p < B.m * B.p := by
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  exact R.radius.trans ((mul_lt_mul_of_pos_right B.ym I.po).trans
    (mul_lt_mul_of_pos_left I.op B.pm'))

theorem gain {F : ℝ[X]} (w : Width F) (d : F.natDegree ≤ 3) :
    Gain B.m B.p (χ B) (B.p - I.Ω) (I.G F) := by
  have h₁ := B.Rpos (B.lower_pos B.hm B.ml)
  have h₂ := pos_of_mul_pos_right h₁ (sq_nonneg (B.m-B.τ))
  have a := pairGain B.L B.pm' B.mp (χp B) (χ1 B) I.kp h₂ I.radius
  have b := widthGain B.pm' B.mp (χp B) (χz B) I.kp I.kl w d
  have c := fraction B.xm B.mp I.kp B.τp.le B.τx.le
  exact ((a.mul b I.kp).mul (c.sq I.kp) I.kp).mul I.mainFactor I.kp

end Interp

end
end SPR.N8.Five
