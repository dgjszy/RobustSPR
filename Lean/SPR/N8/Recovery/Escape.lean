import SPR.N8.Recovery.Finite
import SPR.N8.Recovery.Core

/-!
# Only the last contact can escape to infinity

The leading sign of the true even side is positive and the leading
sign of the weak odd side is strictly negative, even at degree loss.
Thus the penultimate row has the wrong height to escape.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- At the compact right endpoint the leading physical coefficient is read. -/
theorem at_top {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 1))
    {p : ℕ → ℝ[X]} {P : ℝ[X]} (d : ℕ)
    (hp : ∀ j, Tendsto (fun n ↦ (p n).coeff j) atTop (𝓝 (P.coeff j))) :
    Tendsto (fun n ↦ compactScalarEval d (p n) (y n)) atTop (𝓝 (P.coeff d)) := by
  rw [← compactScalarEval_one]
  unfold compactScalarEval
  exact tendsto_finsetSum _ fun j _ ↦
    ((hp j).mul (hy.pow _)).mul ((tendsto_const_nhds.sub hy).pow _)

theorem no_penultimate (hy : Tendsto (fun n ↦ u.compact n 7) atTop (𝓝 1)) : False := by
  have hq (k : ℕ) : Tendsto (fun n ↦ (oddAxis (u.s n).weak).coeff k)
      atTop (𝓝 (u.Q.coeff k)) := by
    simp only [Q,coeff_oddAxis]
    exact tendsto_const_nhds.mul (u.tend_coeff _)
  have h₁ : u.Q.coeff 3 < 0 := by
    rw [Q,coeff_oddAxis]
    exact mul_neg_of_neg_of_pos (by norm_num) u.first_coeffs.2.2
  have h₂ : 0 < (u.E (u.sideE 7)).coeff 4 := by rw [E,even_top]; exact one_pos
  have ho := (at_top hy 3 hq).eventually (gt_mem_nhds h₁)
  have he := (at_top hy 4 (u.tend_E_coeff _)).eventually (lt_mem_nhds h₂)
  obtain ⟨n,hO,hE⟩ := (ho.and he).exists
  have ht := u.point_pos n 7
  have hd := natDegree_numeratorPoly_le (u.s n).witness.cert.weak
  change compactScalarEval 3 (oddAxis (u.s n).weak) (u.compact n 7) < 0 at hO
  change 0 < compactScalarEval 4 (evenEnd (u.s n).source (u.sideE 7)) (u.compact n 7) at hE
  rw [compact,compactScalarEval_at_physical (oddAxis_degree_le hd) ht.le] at hO
  rw [compact,compactScalarEval_at_physical (end_degree _ _).1 ht.le] at hE
  rw [div_lt_iff₀ (by positivity),zero_mul] at hO
  have he' := (div_pos_iff_of_pos_right (by positivity)).mp hE
  rw [(u.readings n 7).1] at he'
  have hl := u.height_sign n 7
  norm_num at hl
  have h := mul_pos_of_neg_of_neg (neg_neg_of_pos ht) hO
  exact he'.not_gt (mul_neg_of_pos_of_neg h hl)

theorem physical_of_lt {j : Fin 9} {y : ℝ} (ht : y < 1)
    (hl : Tendsto (fun n ↦ u.compact n j) atTop (𝓝 y)) :
    Tendsto (fun n ↦ u.point n j) atTop (𝓝 (y/(1-y))) := by
  apply (hl.div (tendsto_const_nhds.sub hl) (sub_pos.mpr ht).ne').congr'
  filter_upwards with n
  change u.compact n j / (1-u.compact n j) = u.point n j
  rw [div_eq_iff (sub_pos.mpr (u.compact_mem n j).2).ne']
  have h := u.point_pos n j
  unfold compact
  field_simp
  ring

theorem compact_mono (n : ℕ) : StrictMono (u.compact n) := by
  intro i j hij
  have hi := u.point_pos n i
  have hj := u.point_pos n j
  rw [compact,compact,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [u.point_mono n hij]

end
end SPR.N8.Shift.Run
