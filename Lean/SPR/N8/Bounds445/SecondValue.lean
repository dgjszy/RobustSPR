import SPR.N8.Bounds445.FirstValue
import SPR.N8.Bounds445.First

/-!
# Nonnegative projection terms and the second price correction
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Shape

theorem gSecond (P : Profile) :
    P.g P.G.b = (P.G.b^2+(1-P.G.b)^2*P.V)/P.n + 2*(P.G.b*(1-P.G.b))*P.ξ := by
  rw [Profile.g,P.square,Profile.ξ]
  ring

theorem corr (P : Profile) :
    1+(1-P.G.b)*P.G.δ*(1/P.G.k-1) = correction P.G := by
  unfold Shape.correction
  rw [← P.G.m_eq]
  ring

theorem gain₀ (P : Profile) :
    P.G.b+(1-P.G.b)*P.κ = ratioX P.G := by
  have ht := P.G.xp
  unfold ratioX Profile.κ
  field_simp
  ring

include h

theorem valueB (hp : b.pos = true) : Lo b.valueB (P.g P.G.b) := by
  have hu := mixLo h.b h.u P.G.b1.le P.u1
  rw [h.signPos hp] at hu
  have he : P.xp = P.ξ := by
    have ht : 0 ≤ P.U := by simpa only [hp,if_true] using h.sign
    exact max_eq_left (div_nonneg ht P.np.le)
  have hx := h.x
  rw [he] at hx
  have hl := ((h.b.square.add ((h.B.comp P.G.b1.le).square.mul h.v)).div h.N P.np).add
    (((h.b.mul (h.B.comp P.G.b1.le)).mul hx).times 2)
  apply ((hu.square.to (value₀ P _)).div h.N P.np).best
  exact hl.to (by
    have hh := gSecond P
    unfold Profile.g at hh
    push_cast
    linarith only [hh])

theorem gainB : Lo b.gainB (ratioX P.G) :=
  (mixLo h.b h.kLo P.G.b1.le (κ₁ P)).to (gain₀ P).le

theorem correction : Lo b.correction (Shape.correction P.G) := by
  have hu := ((Lo.one.div h.K P.G.kp).sub Hi.one ((one_le_div P.G.kp).mpr P.G.kl.le))
  exact (Lo.one.add (((h.B.comp P.G.b1.le).mul h.d).mul hu)).to (corr P).le

end Fits

end
end SPR.N8.Bounds445
