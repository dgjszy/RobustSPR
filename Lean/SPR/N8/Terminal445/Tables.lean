import SPR.N8.Terminal445.Mean
import SPR.N8.Terminal445.Translated
import SPR.N8.Terminal445.PrimedRatio

/-!
# Both finite caps for the actual last reading
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

theorem shifted_bound :
    P.Z₁ ≤ (1 - P.G.t) * Cap445.shifted T.z' T.s' T.t' T.l' := by
  have hx : 0 < T.f' T.g' :=
    div_pos (add_pos T.g'p T.l'p) (add_pos zero_lt_one (mul_pos T.z'p T.g'p))
  apply le_of_mul_le_mul_right _ (mul_pos (T.fp T.Dp) (mul_pos T.scale_pos hx))
  rw [← T.shifted_eq]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    T.g'_le (T.fp T.Dp).le) P.Z₁_nn) T.key

include T

/-- Table indexed by the lower bound on the first odd root coordinate. -/
theorem simple {a c e : ℕ} (ha : (a, c, e) ∈ Cap445.Chart.simple)
    (hp : 0 < (a : ℝ)) (he : 0 < (e : ℝ)) (hi : 1 ≤ (a : ℝ) * P.G.i) :
    P.Z₁ ≤ (1 - P.G.t) * ((c : ℝ) / e) :=
  T.shifted_bound.trans (mul_le_mul_of_nonneg_left (T.shifted_chart ha hp he hi)
    (sub_nonneg.mpr (P.G.tj.trans P.G.J1).le))

/-- Table retaining both the first odd coordinate and the weak coordinate w. -/
theorem refined {a c e : ℕ} (ha : (a, c, e) ∈ Cap445.Chart.refined)
    (hp : 6 ≤ (a : ℝ)) (he : 0 < (e : ℝ)) (hi : (a : ℝ) ≤ 10 * (2 * P.G.i - 3 * P.G.w)) :
    P.Z₁ ≤ P.M * (1 - P.G.t / 2) * ((c : ℝ) / e) := by
  have hh : 0 < (a : ℝ) := by linarith only [hp]
  have ht : 0 < 1 - P.G.t / 2 := by linarith only [P.G.tj, P.G.J1]
  exact T.original_bound.trans (mul_le_mul_of_nonneg_left
    (Cap445.region T.bounds ha hp he T.sp T.σp (T.length hh hi) (T.product hi)
      (T.weight hi) T.grow) (mul_pos P.Mp ht).le)

end Trace

end
end SPR.N8.Terminal445
