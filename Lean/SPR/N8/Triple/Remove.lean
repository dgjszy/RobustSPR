import SPR.N8.Triple.Upper

/-!
# Removing the three squares on the upper corner
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Twin Early

theorem remove {P : ℝ[X]} {b m p : ℝ} (hb : 0 < b) (hm : b < m) (hp₀ : m <
      p) (hp : Ray P) (hd : P.natDegree ≤ 8)
    (ht : 0 < P.coeff 8) (hτ : P.eval b = 0) (hx : P.eval m = 0)
    (hy : P.eval p = 0) :
    ∃ L : Pair, ∀ z, P.eval z =
      P.coeff 8 * ((z - b) ^ 2 * (z - m) ^ 2 * (z - p) ^ 2 * L.val z) := by
  obtain ⟨J, hj⟩ := Head.extract hp hd (hb.trans hm) hp₀ hx hy
  have hz : J.eval b = 0 := by
    rw [hj.factor] at hτ
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hτ).resolve_right
      (sq_pos_of_pos (sub_pos.mpr hm)).ne')).resolve_right
      (sq_pos_of_pos (sub_pos.mpr (hm.trans hp₀))).ne'
  obtain ⟨R, hr, hrd, hf, _⟩ := hj.ray.remove hb hz
  have dh := hj.degree
  have hd' : R.natDegree ≤ 2 := by omega
  have he : J = R * (C b - X) ^ 2 := by
    apply Polynomial.funext
    intro z
    simp [hf]
  have hs : P.coeff 8 = R.coeff 2 := by
    rw [← hj.top, he, show 4 = 2 + 2 by rfl, coeff_mul_add_eq_of_natDegree_le hd'
      (show ((C b - X) ^ 2).natDegree ≤ 2 by compute_degree)]
    simp [sq, sub_mul, mul_sub]
  obtain ⟨L, he⟩ := Twin.two hd' (hs ▸ ht) hr
  refine ⟨L, fun z => ?_⟩
  rw [hj.factor, hf, he, hs]
  ring

end
end SPR.N8.Triple
