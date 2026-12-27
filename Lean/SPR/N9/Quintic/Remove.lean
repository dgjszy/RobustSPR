import SPR.N9.Quintic.Terms
import SPR.N8.Head.Propagation

/-!
# Subtracting the fifth degree by preserving the central reading

One correction sets the fifth coefficient to zero. The second
correction restores precisely the required fourth coefficient.
-/

namespace SPR.N9.Quintic

open Polynomial SPR.N8.Head

noncomputable section

variable {p : ℝ[X]} {r a b c x y g j q W A : ℝ}

def corrected (p : ℝ[X]) (r c g j q W : ℝ) :=
  p - C q * ((X - C c)*(X - C c)*(X - C g)*(X - C j)*(X - C 0)) +
    C W * ((X - C c)*(X - C c)*(X - C g)*(X - C r))

theorem terms (hp : p.natDegree ≤ 5) (hq : p.coeff 5 = q)
    (hA : p.coeff 4 + q * (2 * c + g + j) + W = A) :
    Terms (corrected p r c g j q W) 4 0 A := by
  have h : Terms p 4 q (p.coeff 4) := ⟨hp,hq,rfl⟩
  have h₁ := ((Terms.four c c g j).times 0).scale q
  have h₂ := (Terms.four c c g r).scale W
  have ht := Terms.lower h₂.degree
  rw [h₂.top] at ht
  convert! (h.minus h₁).plus ht using 1 <;> linarith only [hA]

theorem eval_corrected (p : ℝ[X]) (r c g j q W t : ℝ) :
    (corrected p r c g j q W).eval t =
      p.eval t - q*(t-c)^2*t*(g-t)*(j-t) - W*(t-c)^2*(g-t)*(t-r) := by
  simp only [corrected,eval_add,eval_sub,eval_mul,eval_C,eval_X]
  ring

/-- The correction to the rational quotient is a sum of three convex terms. -/
def cost (r c j q W t : ℝ) :=
  q * (t-c)^2 + q*r * ((t-c)^2/(t-r)) + W * ((t-c)^2/(j-t))

theorem read (p : ℝ[X]) (c q W : ℝ) {t : ℝ} (hr : r < t) (hg : t < g) (hj : g ≤ j) :
    value (corrected p r c g j q W) r g j t =
      value p r g j t - cost r c j q W t := by
  have h₁ := sub_pos.mpr hr
  have h₂ := sub_pos.mpr hg
  have h₃ := sub_pos.mpr (hg.trans_le hj)
  rw [value,eval_corrected,value,cost]
  field_simp
  ring

theorem center (p : ℝ[X]) (r c g j q W : ℝ) :
    value (corrected p r c g j q W) r g j c = value p r g j c := by
  simp [value,eval_corrected]

end
end SPR.N9.Quintic

