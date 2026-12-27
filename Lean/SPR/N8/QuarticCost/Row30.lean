import SPR.N8.QuarticCost.Check

/-!
# Scalar row 3, lower endpoint in ζ
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

set_option maxHeartbeats 6500000 in
-- Six low-degree polynomials share the same three positive denominators.
theorem row30 {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    let a : ℝ := 7/10+x
    let M := 2*a+2+y
    let z : ℝ := (a+2)/(M+2)
    let O := M*u/(1+u)
    Check a a M O z 1 1 1 := by
  dsimp only [Check,Fp,Fc,Fs,S,F]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    field_simp
    rw [← sub_pos]
    ring_nf
    positivity

end
end SPR.N8.QuarticCost
