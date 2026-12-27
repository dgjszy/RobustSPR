import SPR.N9.RentDrop.Ratio
import SPR.N9.RentDrop.Secant

/-!
# Two interlaced groups of late roots

A pair of ordered factors on each axis suffices to compare the entire
gain with a square based at an earlier position.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open RentDrop

variable (D : Frame)

theorem bridge {v : ℝ} (hv : D.b < v) (hd : v ≤ D.d) :
    Falls (D.cash D.τ) (D.cash D.a) (D.cash D.b) (scale D.τ D.a D.b v) := by
  have hd' := D.dx.trans D.xβ
  have hh := hd'.trans D.βh
  have e := step D.τa D.ab' hv hd hh
  have f := step D.τa D.ab' hv (hd.trans (hh.trans (D.hm.trans D.mj)).le)
    (D.jδ.trans D.δl)
  have g := step D.τa D.ab' hv (hd.trans hd'.le) (D.βk.trans D.kγ)
  have k := step D.τa D.ab' hv (hd.trans (hh.trans D.hν).le) D.νδ
  exact (((e.mul f).mul g).mul k).scale D.pp

private theorem exchange {a b t u : ℝ} (ha : a < b) (hb : b < t) (ht : t < u) :
    (t - a) / (u - a) * ratio a b u = (t - b) / (u - b) * ratio a b t := by
  have h₁ := sub_pos.mpr hb
  have h₂ := sub_pos.mpr (hb.trans ht)
  have h₃ := sub_pos.mpr ((ha.trans hb).trans ht)
  unfold ratio
  field_simp

def fourWith (f : ℝ → ℝ) (a b c d : ℝ) := f a * f b * f c * f d

theorem transfer :
    let R := ratio D.a D.b
    D.cash D.a * fourWith R D.h D.l D.γ D.δ =
      D.cash D.b * fourWith R D.d D.j D.β D.ν := by
  have e := exchange D.ab' D.bd' (D.dx.trans (D.xβ.trans D.βh))
  have f := exchange D.ab' D.bj' (D.jδ.trans D.δl)
  have g := exchange D.ab' (D.bx.trans D.xβ) (D.βk.trans D.kγ)
  have k := exchange D.ab' D.bν' D.νδ
  dsimp only [fourWith,cash,rent]
  convert congrArg (D.p * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) e f) g) k) using 1 <;> ac_rfl

end
end SPR.N9.Twelve.Frame
