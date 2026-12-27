import SPR.N9.Spaced.Origin
import SPR.N8.TailPeak.Frame

/-!
# Moving the same residual and both full widths to an earlier origin
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


structure Axis (B : Data) where
  ρ : ℝ
  rp : 0 < ρ
  re : ρ < B.ε
  qp : 0 < B.L.val (-ρ)
  long : (B.m + ρ) * (B.p + ρ) < (B.h + ρ) * (B.l + ρ)
  actual : Late B

namespace Axis

variable {B : Data} (F : Axis B)

def A : Layout :=
  ⟨B.τ + F.ρ,
    B.r + F.ρ,
    B.a + F.ρ,
    B.c + F.ρ,
    B.s + F.ρ,
    B.u + F.ρ,
    B.v + F.ρ,
    B.d + F.ρ,
    B.x + F.ρ,
    B.y + F.ρ,
    B.h + F.ρ,
    B.j + F.ρ,
    B.p + F.ρ,
    B.l + F.ρ,
    B.m + F.ρ,add_pos B.τp F.rp,
    add_lt_add_left B.τr _,
    add_lt_add_left B.ra _,
    add_lt_add_left B.ac _,
    add_lt_add_left B.cs _,
    add_lt_add_left B.su _,
    add_lt_add_left B.uv _,
    add_lt_add_left B.vd _,
    add_lt_add_left B.dx _,
    add_lt_add_left B.xy _,
    add_lt_add_left B.yh _,
    add_lt_add_left B.hj _,
    add_lt_add_left B.jp _,
    add_lt_add_left B.pl _,
    add_lt_add_left B.hm _,
    add_lt_add_left B.mp _⟩


def L : Pair :=
  ⟨B.L.m + F.ρ,B.L.val (-F.ρ),F.qp,by
    intro t ht
    have hh := extended (F := B) (t := t - F.ρ) (by linarith only [ht,F.re])
    unfold Pair.val quad at hh ⊢
    linarith only [hh]⟩

def E := taylor (-F.ρ) B.E
def D := taylor (-F.ρ) B.D

theorem transferred (t : ℝ) : F.A.S F.L t = B.S B.L (t - F.ρ) := by
  have he : F.L.val t = B.L.val (t - F.ρ) := by
    simp only [L,Pair.val,quad]
    ring
  have hx (x : ℝ) : t - (x + F.ρ) = t - F.ρ - x := by ring
  rw [Layout.S,Layout.R,he]
  simp only [Layout.S,Layout.R,Layout.V,A,hx]

theorem X (t : ℝ) :
    B.δ * F.A.X t * F.E.eval t = B.δ * B.X (t - F.ρ) * B.E.eval (t - F.ρ) := by
  have hh (x : ℝ) : x + F.ρ - t = x - (t - F.ρ) := by ring
  simp only [Layout.X,A,hh,E,taylor_eval,show t + -F.ρ = t - F.ρ by ring]

theorem T (t : ℝ) :
    B.γ * TailPeak.core F.A t * F.D.eval t =
      B.γ * Spur.core B.toLayout (t - F.ρ) * B.D.eval (t - F.ρ) := by
  have hh (x : ℝ) : x + F.ρ - t = x - (t - F.ρ) := by ring
  simp only [TailPeak.core,Spur.core,A,hh,D,taylor_eval,show t + -F.ρ = t - F.ρ by ring]

end Axis

end
end SPR.N9.Spaced

