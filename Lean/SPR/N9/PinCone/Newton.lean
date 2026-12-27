import SPR.N9.PinCone.Secant
import SPR.N9.PinCone.Early

/-!
# The terminal weak root turns all higher differences positive

Start at j, then remove d and c. This produces a quadratic through
the three weak cubic roots with a strictly positive second difference.
The remainder divided by the monic weak cubic is in the strict cone.
-/
namespace SPR.N9.PinCone
open Set Shift Polynomial
noncomputable section
variable {p q h j d a k : ℝ} {u f : ℝ → ℝ}

def quad (j d A B C t : ℝ) := A + (t-j)*(B+(t-d)*C)

def Controlled (p j d a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (A B C : ℝ) (r : ℝ → ℝ), 0 < C ∧ Strong 0 p r ∧
    ∀ t ∈ Ioo 0 p, f t = quad j d A B C t + (t-j)*(t-d)*(t-a)*r t

theorem controlled (hu : Strong 0 p u)
    (hj : j ∈ Ioo 0 p) (hd : d ∈ Ioo 0 p) (ha : a ∈ Ioo 0 p)
    (hh : h < j) (e : ∀ t ∈ Ioo 0 p, f t = k + (t - h) * u t) :
    Controlled p j d a f := by
  obtain ⟨b,hb,eb⟩ := hu.step hj
  have hu' := hu.plus hb (sub_pos.mpr hh)
  obtain ⟨c,hc,ec⟩ := hu'.step hd
  obtain ⟨r,hr,er⟩ := hc.step ha
  refine ⟨f j,u d+(j-h)*b d,c a,r,hc.pos ha,hr,?_⟩
  intro t ht
  rw [e t ht,e j hj,quad]
  have ee := ec t ht
  dsimp only at ee
  linear_combination (j-h) * eb t ht + (t-j) * ee + (t-j)*(t-d) * er t ht

variable {D : Data} {M : ℝ[X]}

theorem Rising.controlled (hR : Rising D M p q)
    (hj : j ∈ Ioo 0 p) (hd : d ∈ Ioo 0 p) (ha : a ∈ Ioo 0 p)
    (hh : D.w 6 < j) :
    Controlled p j d a (ratio M p q) := by
  obtain ⟨c,u,hc,hu,e⟩ := hR
  exact PinCone.controlled hu hj hd ha hh e

end
end SPR.N9.PinCone
