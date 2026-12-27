import SPR.N8.Shared44.Source
import SPR.N8.Shared44.Readings

/-!
# Four exact transfer identities in the second-root coordinate
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Basis

variable (B : Basis)

def lead := B.R ^ 2 * (B.P.h - B.P.s) * (B.P.l - B.P.s)

theorem lp : 0 < B.lead :=
  mul_pos (mul_pos (sq_pos_of_pos B.rp) (sub_pos.mpr B.sh)) (sub_pos.mpr B.sl)

theorem past (t : ℝ) {x v : ℝ} (hx : B.R * x = B.P.s - v) (hp : 0 < x) :
    B.atT t - v = (B.P.s - v) * (1 + t / x) := by
  rw [atT, ← hx, mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hp.ne', hx]
  ring

theorem future (t : ℝ) {x v : ℝ} (hx : x * (v - B.P.s) = B.R) :
    v - B.atT t = (v - B.P.s) * (1 - x * t) := by
  unfold atT
  linear_combination t * hx

theorem reflect (t : ℝ) {x v : ℝ} (hx : x * (v - B.P.s) = B.R) :
    B.atT t - v = (B.P.s - v) * (1 - x * t) := by
  linarith only [B.future t hx]

theorem step (t : ℝ) : B.atT t = B.P.s * (1 + t / B.G.s) := by
  have hh := B.past t (v := 0) (B.s.trans (sub_zero _).symm) B.G.sp
  simpa using hh

theorem axisX (t : ℝ) : B.X (B.atT t) = B.lead * ev B.G t := by
  have hr : B.P.r - B.atT t = -B.R * (1 + t) := by rw [atT, Units.R]; ring
  have hs : B.P.s - B.atT t = -B.R * t := by rw [atT]; ring
  rw [X, hr, hs, B.future t B.h, B.future t B.l]
  unfold lead ev
  ring

theorem axisT (t : ℝ) : B.P.T (B.atT t) = B.P.T B.P.s * od B.G t := by
  unfold Bridge112.Positions.T Bridge112.Positions.B od
  rw [B.future t B.d, B.future t B.j, B.past t B.c B.G.cp, B.step]
  ac_rfl

theorem axisH (t : ℝ) : B.P.H (B.atT t) = B.P.H B.P.s * low B.G t := by
  have hh : B.P.η - B.atT t = (B.P.η - B.P.s) * (1 + t / B.G.i) := by
    linarith only [B.past t B.i B.G.ip]
  unfold Bridge112.Positions.H Bridge112.Positions.M low
  rw [B.future t B.K, B.future t B.N, hh]
  ac_rfl

theorem axisS (t : ℝ) : B.S (B.atT t) = B.S B.P.s * B.Q.Z t := by
  have he : B.atT t - B.P.τ = (B.P.s - B.P.τ) * (1 + B.G.Δ * t) := by
    unfold atT
    linear_combination -t * B.δ
  rw [S, B.reflect t B.x, B.reflect t B.y, he, atT, B.scaled]
  simp only [Shape.Z, S, mul_pow, mul_assoc, mul_left_comm, mul_comm]

end Basis

end
end SPR.N8.Shared44
