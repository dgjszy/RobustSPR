import SPR.N9.Laurent.Curve
import SPR.N9.Laurent.Mean
import SPR.N9.Laurent.Quadratic

/-!
# Translated spectra, the simple pole and its companion factor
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


open Tail56 (shift mean)
open Five (frac)

def n := mean F.D F.A.p - 1

theorem nn : -1 ≤ F.n := by
  unfold n
  linarith only [(range F.dw F.A.ppos).1]

theorem n3 : F.n ≤ 3 := by
  unfold n
  linarith only [(range F.dw F.A.ppos).2]

def meter (b : Bool) : Meter :=
  ⟨F.A.m,F.A.p,F.A.x,F.o,F.n,b,F.A.xpos,F.A.xm,F.A.mp,F.A.xy.trans F.yo,F.op,F.nn,F.n3⟩

def Z (t : ℝ) :=
  ((t - F.I.ρ) * (t - F.β)) * F.A.V t / (t * F.A.U t)

def line (t : ℝ) := F.I.ζ * (t - F.o)

def main (t : ℝ) :=
  frac F.β F.A.u t ^ 2 * frac F.A.r F.A.v t * frac F.A.s F.A.v t

def G (b : Bool) (t : ℝ) :=
  F.L t / t / shift b t * frac F.I.ρ F.A.τ t ^ 2 * F.main t

def companion (C : ℝ → ℝ) (σ t : ℝ) := (t - F.I.ρ + σ) * C (t - F.I.ρ)

def kernel (C : ℝ → ℝ) (σ t : ℝ) :=
  F.companion C σ t / (t ^ 2 * (t - F.I.ρ) ^ 2)

def J (b : Bool) (C : ℝ → ℝ) (σ t : ℝ) :=
  (F.I.ω⁻¹ * F.kernel C σ t * F.main t) * (F.D.eval t / t / shift b t)

theorem rs : F.I.ρ < F.A.τ := lt_add_of_pos_left _ F.B.τp
theorem ry : F.I.ρ < F.A.y := F.rs.trans (F.A.τx.trans F.A.xy)
theorem kp : 0 < F.A.p - F.o := sub_pos.mpr F.op
theorem um : F.A.u < F.A.m := F.A.uv.trans F.A.vm

theorem Upos {t : ℝ} (h : F.A.v < t) : 0 < F.A.U t :=
  mul_pos (sub_pos.mpr (F.A.uv.trans h)) (sub_pos.mpr h)

theorem moved {t : ℝ} (h : F.A.y < t) : F.B.y < t - F.I.ρ := (lt_sub_iff_add_lt).mpr h

theorem U (t : ℝ) : F.A.U t = F.B.U (t - F.I.ρ) := by
  simp only [Layout.U,A]
  ring
theorem V (t : ℝ) : F.A.V t = F.B.V (t - F.I.ρ) := by
  simp only [Layout.V,A]
  ring
theorem Xeq (t : ℝ) : F.A.X t = F.B.X (t - F.I.ρ) := by
  have hh (x : ℝ) : x+F.I.ρ-t = x-(t-F.I.ρ) := by ring
  simp only [Layout.X,A,hh]

end Frame

end
end SPR.N9.Laurent

