import SPR.N9.Chord66.Estimate
import SPR.N9.Quartet.Remote

/-!
# The seven true factor pairs of the projection
-/
namespace SPR.N9.Chord66
noncomputable section

open Polynomial Quartet
variable {L : Frame} {I : Plot L} {P : Bridge I} (R : Roots P)

def top (t : ℝ) := -I.b t * I.Y t
def bottom (t : ℝ) := R.front t * (P.k*(R.a-t))

theorem links : Link L.u L.v I.β (top (I := I)) (bottom R) := by
  have he := I.βu
  have h₁ := Link.early he L.uv I.τβ le_rfl
  have h₂ := Link.early he L.uv R.tg R.gb.le
  have h₃ := Link.early he L.uv ((neg_neg_of_pos I.gp).trans R.fp)
    ((R.ft.trans R.tg).trans R.gb).le
  have h₄ := Link.late he L.uv (L.vp.trans L.pw) I.wW.le
  have h₅ := Link.last he L.uv (L.vp.trans L.pw)
  have h₆ := Link.last he L.uv (L.vp.trans I.pZ)
  have h₇ := Link.late he L.uv I.vΩ R.oa
  have h := ((((((h₁.mul h₂ he).mul h₃ he).mul h₄ he).mul h₅ he).mul h₆ he).mul h₇ he).scale
    (Plot.ζp (L := L)) R.kp
  convert h using 1
  · funext t
    dsimp [top,Plot.b,Plot.Y,Frame.core]
    ring
  · funext t
    dsimp [bottom,Roots.front,Plot.a]
    ring

variable (K : Remainder P)

theorem joint (t : ℝ) :
    bottom R t * (R.b-t) - top (I := I) t = (t-L.u)*(t-L.v)*K.C t := by
  have h := K.first t
  rw [R.product] at h
  unfold Frame.U at h
  unfold bottom top
  linarith only [h]

theorem differentiable : DifferentiableAt ℝ K.C L.v := by
  obtain ⟨q,_,_,hq⟩ := K.form
  rw [show K.C = fun t => q.eval t from funext hq]
  exact (q.hasDerivAt L.v).differentiableAt

end
end SPR.N9.Chord66
