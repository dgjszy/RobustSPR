import SPR.N9.Quintic.Cap

/-!
# An early test based beyond the price point

Propagation may start at the center itself. The two right poles
are unordered, and the shift in the first test can differ from c.
-/

namespace SPR.N9.Quintic

open Polynomial SPR.N8.Head

noncomputable section

variable {p : ℝ[X]} {r a b c u y g j q W A : ℝ}

/-- The octic four-degree chord lemma applies to a quintic after
subtracting the initial residue and the exact fourth coefficient. -/
private theorem shifted_ordered (hd : p.natDegree ≤ 5) (hq : p.coeff 5 = q) (ht : 0 ≤ q)
    (hA : 0 ≤ A) (hW : p.coeff 4 + q * (2 * c + g + j) ≤ A)
    (h₁ : q * (r - c) ^ 2 * r * (g - r) * (j - r) ≤ p.eval r) (h₂ : 0 ≤ p.eval g)
    (hr : 0 ≤ r) (ha : r < a) (hab : a < b) (hb : b < c)
    (hu : c < u) (hy : c < y) (hg : y < g) (hj : g ≤ j)
    (he : value p r g j a * (u - a) < value p r g j b * (u - b))
    (hl : value p r g j y < value p r g j c) :
    value p r g j c < A * ((u-a)+(c-b)) := by
  let W := A - (p.coeff 4 + q*(2*c+g+j))
  have hw : 0 ≤ W := sub_nonneg.mpr hW
  let N := corrected p r c g j q W
  have hn : Terms N 4 0 A := terms hd hq (by dsimp [W]; ring)
  have nr : 0 ≤ N.eval r := by
    rw [show N = _ from rfl,eval_corrected,sub_self,mul_zero,sub_zero]
    exact sub_nonneg.mpr h₁
  have ng : 0 ≤ N.eval g := by simpa [N,eval_corrected] using h₂
  have cg := hy.trans hg
  have ac := hab.trans hb
  have rb := ha.trans hab
  have he' : value N r g j a * (u-a) < value N r g j b * (u-b) := by
    rw [show N = _ from rfl,read _ _ _ _ ha (ac.trans cg) hj,read _ _ _ _ rb (hb.trans cg) hj]
    have h₃ := early hr ha hab hb (cg.trans_le hj) ht hw
    have h₄ := cost_nn (c := c) hr ha (ac.trans (cg.trans_le hj)) ht hw
    linarith only [he,mul_le_mul_of_nonneg_right h₃ (sub_pos.mpr (hb.trans hu)).le,
      mul_nonneg h₄ (sub_pos.mpr hab).le]
  have hl' : value N r g j y < value N r g j c := by
    rw [show N = _ from rfl,center,read _ _ _ _ (ha.trans (ac.trans hy)) hg hj]
    exact (sub_le_self _ (cost_nn hr (ha.trans (ac.trans hy)) (hg.trans_le hj) ht hw)).trans_lt hl
  have h₁ := SPR.N8.Head.propagate hn.below (hn.next.symm ▸ hA) nr ng ha hab hb.le hy hg hj hl'
  have h₂ := SPR.N8.Head.propagate hn.below (hn.next.symm ▸ hA) nr ng rb hb le_rfl hy hg hj hl'
  change value N r g j b - _ < N.coeff 4 * _ at h₁
  rw [show N.coeff 4 = A from hn.next] at h₁ h₂
  have h₃ : value N r g j b < A * (u-a) := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hab).le
    linarith only [he',mul_lt_mul_of_pos_right h₁ (sub_pos.mpr (ac.trans hu))]
  rw [← center p r c g j q W]
  change value N r g j c < _
  linarith only [h₂,h₃]

theorem swap (p : ℝ[X]) (r g j t : ℝ) : value p r g j t = value p r j g t := by
  unfold value
  rw [mul_right_comm (t-r)]

theorem shifted (hd : p.natDegree ≤ 5) (hq : p.coeff 5 = q) (ht : 0 ≤ q)
    (hA : 0 ≤ A) (hW : p.coeff 4 + q * (2 * c + g + j) ≤ A)
    (h₁ : q * (r - c) ^ 2 * r * (g - r) * (j - r) ≤ p.eval r) (h₂ : 0 ≤ p.eval g)
    (hr : 0 ≤ r) (ha : r < a) (hab : a < b) (hb : b < c)
    (hu : c < u) (hy : c < y) (hg : y < g) (hj : y < j) (h₃ : 0 ≤ p.eval j)
    (he : value p r g j a * (u - a) < value p r g j b * (u - b))
    (hl : value p r g j y < value p r g j c) :
    value p r g j c < A * ((u-a)+(c-b)) := by
  rcases le_total g j with h|h
  · exact shifted_ordered hd hq ht hA hW h₁ h₂ hr ha hab hb hu hy hg h he hl
  rw [swap p r g j] at he hl ⊢
  rw [swap p r g j b] at he
  rw [swap p r g j c] at hl
  rw [add_right_comm (2*c)] at hW
  rw [mul_right_comm _ (g-r)] at h₁
  exact shifted_ordered hd hq ht hA hW h₁ h₃ hr ha hab hb hu hy hj h he hl

end
end SPR.N9.Quintic

