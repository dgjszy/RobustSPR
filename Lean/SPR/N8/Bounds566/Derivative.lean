import SPR.N8.Bounds566.DistancePass
import SPR.N8.Bounds566.Spacing
import SPR.N8.Bounds566.Cap
import SPR.N8.Dyadic.Hinge

/-!
# The signed fourth-contact slope estimate
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem gx (h : Fits A b) : Hi b.gx (A.g * A.X) := h.G.mul h.X
theorem ax (h : Fits A b) : Lo b.ax (A.a * A.X) := h.lowA.mul h.x
theorem ex (h : Fits A b) : Lo b.ex (A.e * A.X) := h.e.mul h.x

theorem charge (h : Fits A b) : Lo b.charge
    (2 + 3 * (A.a * A.X) / (2 * (1 - A.a * A.X)) +
      2 * (A.e * A.X) / (1 - A.e * A.X)) := by
  have ha := A.aX
  have he := A.eX
  have h₀ : Lo (2 * unit) 2 := by simpa using Lo.one.times 2
  have h₁ : Lo (3 * b.ax) (3 * (A.a * A.X)) := by simpa using h.ax.times 3
  have h₂ : Hi (2 * (unit - b.ax)) (2 * (1 - A.a * A.X)) := by
    simpa using (h.ax.comp (sub_nonneg.mp ha.le)).times 2
  have h₃ : Lo (2 * b.ex) (2 * (A.e * A.X)) := by simpa using h.ex.times 2
  exact (h₀.add (h₁.div h₂ (by positivity))).add
    (h₃.div (h.ex.comp (sub_nonneg.mp he.le)) he)

theorem fourth (h : Fits A b) : Lo b.fourth (A.H / A.M) := by
  unfold Cell.fourth
  split
  · rename_i ht
    have hp := div_pos A.Mp A.Hp
    have hz : Lo (3 * b.rx) (3 * A.R A.X) := by simpa using h.rx.times 3
    have hx := h.gx.div (h.gx.comp A.gX.le) (Nat.sub_pos_of_lt ht)
    have hu := signed_bound h.m h.M hx h.charge hz hp.le (by
      apply A.B4.le.trans
      unfold Profile.limit Profile.penalty
      exact le_of_eq (by ring))
    have hh := Lo.one.div hu hp
    rw [one_div_div] at hh
    exact hh
  · exact Lo.zero (div_pos A.Hp A.Mp).le

end Fits

end
end SPR.N8.Bounds566
