import SPR.N8.Terminal445.Affine

/-!
# Two cubic tests and the primed chart
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

theorem seven : T.t' ≤ 7 + 2 * T.s' / 3 := by
  apply le_of_mul_le_mul_left _ (add_pos (by norm_num : (0 : ℝ) < 1 / 3) T.σ'p)
  linear_combination T.translated (by norm_num : (0 : ℝ) ≤ 1 / 3) + 64 / 9 * T.σ'p

theorem odds :
    P.G.i * T.l' * (1 - T.σ') ≤ T.σ' * (1 - T.l') := by
  have hd := T.Dp
  have hv := T.vp
  have hi := P.G.ip
  unfold l' σ' l σ
  field_simp
  linear_combination T.D * P.G.i1

theorem primed_length {a : ℝ} (ha : 0 < a) (hi : 1 ≤ a * P.G.i) (ht : 1 < T.t') :
    T.l' ≤ a / (a + (T.t' - 1)) := by
  have h := T.translated (le_refl 0)
  have hs := T.σ'p
  have hx := sub_pos.mpr T.σ'1
  have hy := sub_pos.mpr ht
  have hl := T.l'p
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linear_combination T.l' * h + a * T.odds + T.l' * (1 - T.σ') * hi

/-- The comparison also holds at each of the three thresholds. -/
theorem shifted_chart {a c e : ℕ} (ha : (a, c, e) ∈ Cap445.Chart.simple)
    (hp : 0 < (a : ℝ)) (he : 0 < (e : ℝ)) (hi : 1 ≤ (a : ℝ) * P.G.i) :
    Cap445.shifted T.z' T.s' T.t' T.l' ≤ (c : ℝ) / e :=
  Cap445.main_shift T.primed ha hp he T.seven (T.primed_length hp hi)

end Trace

end
end SPR.N8.Terminal445
