import SPR.N8.Five.Residual

/-!
# Extracting the residual quadratic of the upper-even lower-odd spectrum
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial Early Twin

/-- The factorization allows any higher multiplicities at the selected
contacts and additional zeros of the residual quadratic. -/
theorem peel {P : ℝ[X]} (hp : Ray P) (hd : P.natDegree ≤ 8) (ht : 0 < P.coeff 8)
    {a b m : ℝ} (ha : 0 < a) (hab : a < b) (hbm : b < m)
    (za : P.eval a = 0) (zb : P.eval b = 0) (zm : P.eval m = 0) :
    ∃ L : Pair, ∀ z, P.eval z = P.coeff 8 *
      (((z - a) * (z - b) * (z - m)) ^ 2 * L.val z) := by
  obtain ⟨J, hj⟩ := Head.extract hp hd ha hab za zb
  have he : J.eval m = 0 := by
    rw [hj.factor] at zm
    have h₁ := sq_pos_of_ne_zero (sub_ne_zero.mpr (hab.trans hbm).ne)
    have h₂ := sq_pos_of_ne_zero (sub_ne_zero.mpr hbm.ne)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp zm).resolve_right h₁.ne')).resolve_right h₂.ne'
  obtain ⟨R, hr, hrd, hf, _⟩ := hj.ray.remove (ha.trans (hab.trans hbm)) he
  have dh := hj.degree
  have hd' : R.natDegree ≤ 2 := by omega
  have hJ : J = R * (C m - X) ^ 2 := by
    apply Polynomial.funext
    intro z
    simp [hf]
  have hs : P.coeff 8 = R.coeff 2 := by
    rw [← hj.top, hJ, show 4 = 2 + 2 by rfl, coeff_mul_add_eq_of_natDegree_le hd'
      (show ((C m - X) ^ 2).natDegree ≤ 2 by compute_degree)]
    simp [sq, sub_mul, mul_sub]
  obtain ⟨L, hl⟩ := Twin.two hd' (hs ▸ ht) hr
  refine ⟨L, fun z => ?_⟩
  rw [hj.factor, hf, hl, hs]
  ring

end
end SPR.N8.Upper566
