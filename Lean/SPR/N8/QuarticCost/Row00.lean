import SPR.N8.QuarticCost.Check

/-!
# Scalar row 0, lower endpoint in ζ
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

set_option maxHeartbeats 6500000 in
-- Six low-degree polynomials share the same three positive denominators.
theorem row00 {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    let a : ℝ := (1/16+1/3*x)/(1+x)
    let M := (3+7*a)/4+y
    let z : ℝ := 1-a^2
    let O := (15/4*a)*u/(1+u)
    Check a (7 / 5 * (1 + a) - 1) M O z (7 / 5) 2 (1 + z) := by
  dsimp only [Check,Fp,Fc,Fs,S,F]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    field_simp
    rw [← sub_pos]
    ring_nf
    positivity

end
end SPR.N8.QuarticCost
