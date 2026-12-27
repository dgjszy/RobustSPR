import SPR.N9.Quintic.Order

/-!
# Quintic chord bound by a single quartic subtraction

Only a value at each of the two poles is required. The corrected
polynomial need not be nonnegative anywhere else.
-/

namespace SPR.N9.Quintic

open Polynomial SPR.N8.Head

noncomputable section

variable {p : ℝ[X]} {r a b c x y g j q W A : ℝ}

/-- The octic four-degree chord lemma applies to a quintic after
subtracting the initial residue and the exact fourth coefficient. -/
theorem cap (hd : p.natDegree ≤ 5) (hq : p.coeff 5 = q) (ht : 0 ≤ q)
    (hA : 0 ≤ A) (hW : p.coeff 4 + q * (2 * c + g + j) ≤ A)
    (h₁ : q * (r - c) ^ 2 * r * (g - r) * (j - r) ≤ p.eval r) (h₂ : 0 ≤ p.eval g)
    (hr : 0 ≤ r) (ha : r < a) (hab : a < b) (hb : b < c)
    (hc : c < x) (hx : x < y) (hg : y < g) (hj : g ≤ j)
    (he : value p r g j a * (c - a) < value p r g j b * (c - b))
    (hl : value p r g j y < value p r g j x) :
    value p r g j c < A * ((c-a)+(c-b)) := by
  let W := A - (p.coeff 4 + q*(2*c+g+j))
  have hw : 0 ≤ W := sub_nonneg.mpr hW
  let N := corrected p r c g j q W
  have hn : Terms N 4 0 A := terms hd hq (by dsimp [W]; ring)
  have nr : 0 ≤ N.eval r := by
    rw [show N = _ from rfl,eval_corrected,sub_self,mul_zero,sub_zero]
    exact sub_nonneg.mpr h₁
  have ng : 0 ≤ N.eval g := by simpa [N,eval_corrected] using h₂
  have cg := hc.trans (hx.trans hg)
  have ac := hab.trans hb
  have rc := ha.trans ac
  have rb := ha.trans hab
  have he' : value N r g j a * (c-a) < value N r g j b * (c-b) := by
    rw [show N = _ from rfl,read _ _ _ _ ha (ac.trans cg) hj,read _ _ _ _ rb (hb.trans cg) hj]
    have h₃ := early hr ha hab hb (cg.trans_le hj) ht hw
    have h₄ := cost_nn (c := c) hr ha (ac.trans (cg.trans_le hj)) ht hw
    linarith only [he,mul_le_mul_of_nonneg_right h₃ (sub_pos.mpr hb).le,
      mul_nonneg h₄ (sub_pos.mpr hab).le]
  have hl' : value N r g j y < value N r g j x := by
    rw [show N = _ from rfl,read _ _ _ _ (rc.trans (hc.trans hx)) hg hj,
      read _ _ _ _ (rc.trans hc) (hx.trans hg) hj]
    linarith only [hl,late hr rc hc hx (hg.trans_le hj) ht hw]
  have hh := SPR.N8.Head.cap hn.below (hn.next.symm ▸ hA) nr ng ha hab hb hc hx hg hj he' hl'
  rw [hn.next,show N = _ from rfl,center] at hh
  exact hh

end
end SPR.N9.Quintic

