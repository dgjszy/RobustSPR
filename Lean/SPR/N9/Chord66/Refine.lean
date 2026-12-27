import SPR.N9.Chord66.Lower
import SPR.N9.Chord66.Savings

/-!
# Split the true distant pole before applying the derivative test
-/
namespace SPR.N9.Chord66
noncomputable section

open Polynomial Quartet
variable {L : Frame} {I : Plot L} {P : Bridge I} (R : Roots P)

def inner (t : ℝ) := (1 + L.W.coeff 4)*(I.Ω-t)*I.Y t

theorem inner_link : Link L.u L.v I.β (inner (I := I)) (bottom R) := by
  have he := I.βu
  have h₁ := Link.early he L.uv I.τβ le_rfl
  have h₂ := Link.early he L.uv R.tg R.gb.le
  have h₃ := Link.early he L.uv ((neg_neg_of_pos I.gp).trans R.fp)
    ((R.ft.trans R.tg).trans R.gb).le
  have h₄ := Link.late he L.uv (L.vp.trans L.pw) I.wW.le
  have h₅ := Link.last he L.uv (L.vp.trans L.pw)
  have h₆ := Link.late he L.uv I.vΩ R.oa
  have h := (((((h₁.mul h₂ he).mul h₃ he).mul h₄ he).mul h₅ he).mul h₆ he).scale
    (Plot.ζp (L := L)) R.kp
  convert h using 1
  · funext t
    dsimp [inner,Plot.Y,Frame.core]
    ring
  · funext t
    dsimp [bottom,Roots.front,Plot.a]
    ring

def epsilon := 1/(R.b-L.v) - 1/(I.Z-L.v)

variable (K : Remainder P)

theorem refined :
    -(top (I := I) L.v)*epsilon R*(1+(L.u-I.β)/(R.b-L.u)) ≤ (L.v-I.β)*K.C L.v := by
  have he (t : ℝ) : inner (I := I) t * (I.Z-t) = top (I := I) t := by
    unfold inner top Plot.b
    ring
  have h := (inner_link R).saving I.βu L.uv (L.vp.trans R.pb) R.bZ (differentiable K)
    (fun t => by rw [he]; exact joint R K t)
  have h₀ := joint R K L.v
  rw [sub_self,mul_zero,zero_mul] at h₀
  have hz := sub_pos.mpr (L.vp.trans I.pZ)
  have hb := sub_pos.mpr (L.vp.trans R.pb)
  have hh : top (I := I) L.v * epsilon R = bottom R L.v - inner (I := I) L.v := by
    unfold epsilon
    rw [mul_sub,mul_one_div,mul_one_div,div_eq_iff hb.ne' |>.mpr (sub_eq_zero.mp h₀).symm,
      (div_eq_iff hz.ne').mpr (he L.v).symm]
  rwa [neg_mul,hh]

end
end SPR.N9.Chord66
