import SPR.N9.Laurent.Other

/-!
# Four positive zeros account for both denominators in the companion kernel
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


open Five (Up frac fracDerivative)
open Five.Interp (upConst)

private theorem fraction {p a b : ℝ} (ha : a < b) (hp : b < p) : Up p (frac a b) :=
  ⟨div_pos (sub_pos.mpr hp) (sub_pos.mpr (ha.trans hp)),_,fracDerivative (ha.trans hp) b,
    div_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg _)⟩

theorem upMain : Up F.A.p F.main := by
  have hv := F.A.vm.trans F.A.mp
  have a := fraction F.bu (F.A.uv.trans hv)
  have d := fraction (F.A.ra.trans F.A.av) hv
  have e := fraction F.A.sv hv
  exact (a.sq.mul d).mul e

theorem upKernel (H : F.Factor) : Up F.A.p (F.kernel H.C H.σ) := by
  let R := H.rise
  have ha := F.ry.trans F.A.yp
  have h₁ := fraction (sub_pos.mpr H.sr) ((sub_lt_self F.I.ρ H.ps).trans ha)
  have h₂ := fraction (add_pos R.ui F.I.rp) (add_lt_add_left
    (R.iv.trans (F.B.τx.trans (F.B.xy.trans F.B.yp))) F.I.ρ)
  have h₃ := fraction (lt_add_of_pos_left F.I.ρ (F.B.τp.trans R.vj))
    (add_lt_add_left (R.jx.trans (F.I.bo.trans F.I.op)) F.I.ρ)
  have h₄ := fraction (lt_add_of_pos_left F.I.ρ (F.I.bp.trans R.xk))
    (add_lt_add_left (R.ky.trans F.I.op) F.I.ρ)
  have he : F.kernel H.C H.σ = fun t =>
      (1 + F.I.ζ) * frac 0 (F.I.ρ - H.σ) t * frac 0 (R.i + F.I.ρ) t*
        frac F.I.ρ (R.j + F.I.ρ) t * frac F.I.ρ (R.k + F.I.ρ) t := by
    funext t
    simp only [kernel,companion,R.eq,frac,sub_zero,div_eq_mul_inv,mul_inv_rev,← inv_pow]
    ring
  rw [he]
  exact ((((upConst R.pos F.A.p).mul h₁).mul h₂).mul h₃).mul h₄

end Frame

end
end SPR.N9.Laurent

