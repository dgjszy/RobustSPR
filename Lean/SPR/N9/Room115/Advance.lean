import SPR.N9.Room115.Other

/-!
# A strict bound on the upper price for every nonnegative evaluation point
-/
namespace SPR.N9.Width115.Axis
noncomputable section

open SPR.N8 Polynomial
variable (D : Axis)

def remainder (x : ℝ) :=
  D.E.coeff 2+(D.ρ+D.π+x)*D.E.coeff 3 +
    (D.ρ^2+D.ρ*D.π+D.π^2+(D.ρ+D.π+x)*x)*D.E.coeff 4

theorem remainder_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ D.remainder x := by
  have hr := D.ap.trans D.ar
  have hp := hr.trans D.rp
  have h₂ := D.width.coeff 2
  have h₃ := D.width.coeff 3
  have h₄ := D.width.coeff 4
  unfold remainder
  positivity

theorem upper_identity (x : ℝ) :
    D.g*((D.γ-x)*(D.δ-x))-D.p*((D.k+D.gap-x)*(D.n-x)) =
      D.p*D.extra + D.remainder x := by
  have h := D.account_all x
  unfold allowance surplus at h
  have hs : D.p*(D.n-x) - D.g*((D.δ-x)+D.opening) =
      D.E.coeff 3 + (D.α+D.i+D.k+x)*D.E.coeff 4 := by
    linear_combination D.third_eq + (x-D.δ)*D.top_eq
  rw [D.extra_eq]
  unfold remainder
  have hg := D.top_eq
  have hz : D.extra = D.gap*(D.k-D.i+D.gap)-D.prod := by
    rw [D.extra_eq,rest,opening]
    ring
  have hl : D.gap*(D.k-D.i+D.gap)-D.prod = D.rest-D.gap*D.opening := by
    rw [← hz, D.extra_eq]
  unfold prod at hl
  unfold gap at h hl ⊢
  linear_combination h - (D.α+D.i-D.ρ-D.π)*hs +
    (D.rest-(D.α+D.i-D.ρ-D.π)*D.opening)*hg - D.E.coeff 4*hl

theorem upper {x : ℝ} (hx : 0 ≤ x) :
    D.p*((D.k+D.gap-x)*(D.n-x)) < D.g*((D.γ-x)*(D.δ-x)) := by
  rw [← sub_pos,D.upper_identity]
  exact add_pos_of_pos_of_nonneg (mul_pos D.pp D.extra_pos) (D.remainder_nonneg hx)

end
end SPR.N9.Width115.Axis
