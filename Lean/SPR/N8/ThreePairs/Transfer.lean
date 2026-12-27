import SPR.N8.ThreePairs.Comparison
import SPR.N8.ThreePairs.Quadratic

/-!
# Extracting the early price from a middle chord

All three squared factors are extracted from the same nonnegative
spectrum. Cancelling their ratios on the open chord leaves the
quadratic residual inequality. Reattach the last double root only
after obtaining the earlier tangent estimate.
-/

namespace SPR.N8.Chord

open Polynomial Early

noncomputable section

private theorem dist_sq (x y z : ℝ) :
    dist x y z ^ 2 = (z-y)^2 / (z-x)^2 := by
  rw [dist,div_pow,abs_sub_comm y z,abs_sub_comm x z,sq_abs,sq_abs]

private theorem cancel_squares {S R : ℝ[X]} {u v w x y : ℝ}
    (hx : 0 < x) (huv : u < v) (hvx : v < x) (hxy : x < y) (hyw : y < w)
    (hs : 0 < S.eval x) (ht : 0 ≤ S.eval y)
    (he : ∀ t, S.eval t = R.eval t * (w - t) ^ 2 * (v - t) ^ 2 * (u - t) ^ 2)
    (hl : ratio x y S < y / x * (dist x y u ^ 2 * dist x y v ^ 2 * dist x y w ^ 2)) :
    R.eval y * x < R.eval x * y := by
  let M (t : ℝ) := (u - t) ^ 2 * (v - t) ^ 2 * (w - t) ^ 2
  have hp (t : ℝ) (h₁ : v < t) (h₂ : t < w) : 0 < M t :=
    mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (huv.trans h₁).ne))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁.ne))) (sq_pos_of_pos (sub_pos.mpr h₂))
  have hm := hp x hvx (hxy.trans hyw)
  have hn := hp y (hvx.trans hxy) hyw
  rw [ratio,abs_of_pos hs,abs_of_nonneg ht,dist_sq,dist_sq,dist_sq,div_mul_div_comm,
    div_mul_div_comm,div_mul_div_comm] at hl
  change S.eval y / S.eval x < y * M y / (x * M x) at hl
  rw [div_lt_div_iff₀ hs (mul_pos hx hm),he,he] at hl
  apply lt_of_mul_lt_mul_right _ (mul_pos hm hn).le
  dsimp only [M] at hl ⊢
  linarith only [hl]

/-- Strict descent of the normalized chord supplies the price condition
for the earlier pair. The quotient is allowed additional double zeros. -/
theorem paid {S : ℝ[X]} {a b u v x y w : ℝ} (h : Ray S) (hd : S.natDegree ≤ 8)
    (ha : 0 < a) (hab : a < b) (hbu : b < u) (huv : u < v) (hvx : v < x)
    (hxy : x < y) (hyw : y < w)
    (hu : S.eval u = 0) (hv : S.eval v = 0) (hw : S.eval w = 0) (hs : 0 < S.eval x)
    (hl : ratio x y S < y / x * (dist x y u ^ 2 * dist x y v ^ 2 * dist x y w ^ 2)) :
    Paid S a b u v := by
  have h₁ := ha.trans (hab.trans hbu)
  have h₂ := h₁.trans huv
  have hx := h₂.trans hvx
  have hy := hx.trans hxy
  have h₃ := hy.trans hyw
  have hvw := hvx.trans (hxy.trans hyw)
  obtain ⟨U,hU,du,eu,zu⟩ := h.remove h₁ hu
  obtain ⟨V,hV,dv,ev,zv⟩ := hU.remove h₂ (zu v huv hv)
  obtain ⟨R,hR,dr,er,_⟩ := hV.remove h₃ (zv w hvw (zu w (huv.trans hvw) hw))
  have he (t : ℝ) : S.eval t = R.eval t * (w - t) ^ 2 * (v - t) ^ 2 * (u - t) ^ 2 := by
    rw [eu,ev,er]
  have hc := cancel_squares hx huv hvx hxy hyw hs (h.nonneg _ hy.le) he hl
  have hd' : R.natDegree ≤ 2 := by omega
  intro k hk
  have hbx := hbu.trans (huv.trans hvx)
  obtain ⟨j,hj⟩ := quadratic_residual hd' hR ha hab (hab.trans hbx) hxy hc hk
  refine ⟨_,_,hj.square hab (hbx.trans (hxy.trans hyw)),fun t ht ↦ ?_⟩
  rw [he]
  field_simp

end
end SPR.N8.Chord
