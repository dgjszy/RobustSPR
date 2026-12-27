import SPR.N8.Five.Pattern

/-!
# Removing three double roots in the actual lower spectrum
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Early Twin

/-- Retain the common leading coefficient, including for reflected polynomials. -/
theorem factorS {P : ℝ[X]} (A : Layout) (hp : Ray P) (hd : P.natDegree ≤ 8)
    (ht : 0 < P.coeff 8) (hτ : P.eval A.τ = 0) (hx : P.eval A.x = 0)
    (hy : P.eval A.y = 0) :
    ∃ L : Pair, ∀ z, P.eval z = P.coeff 8 * A.S L z := by
  obtain ⟨J,hj⟩ := Head.extract hp hd A.xpos A.xy hx hy
  have hz : J.eval A.τ = 0 := by
    rw [hj.factor] at hτ
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hτ).resolve_right
      (sq_pos_of_pos (sub_pos.mpr A.τx)).ne')).resolve_right
      (sq_pos_of_pos (sub_pos.mpr (A.τx.trans A.xy))).ne'
  obtain ⟨R,hr,hrd,hf,_⟩ := hj.ray.remove A.τp hz
  have dh := hj.degree
  have hd' : R.natDegree ≤ 2 := by omega
  have he : J = R*(C A.τ-X)^2 := by
    apply Polynomial.funext
    intro z
    simp [hf]
  have hs : P.coeff 8 = R.coeff 2 := by
    rw [← hj.top,he,show 4 = 2+2 by rfl,coeff_mul_add_eq_of_natDegree_le hd'
      (show ((C A.τ-X)^2).natDegree ≤ 2 by compute_degree)]
    simp [sq,sub_mul,mul_sub]
  obtain ⟨L,he⟩ := Twin.two hd' (hs ▸ ht) hr
  refine ⟨L,fun z => ?_⟩
  rw [hj.factor,hf,he,hs,Layout.S,Layout.R,Layout.V]
  ring

theorem factorQ {P : ℝ[X]} (A : Layout) (hp : Ray P) (hd : P.natDegree ≤ 8)
    (ht : 0 < P.coeff 8) (hu : P.eval A.u = 0) (hv : P.eval A.v = 0) :
    ∃ Q, Form 4 1 Q ∧ ∀ z, P.eval z = P.coeff 8 * (A.U z ^ 2 * Q z) := by
  obtain ⟨J,hj⟩ := Head.extract hp hd A.upos A.uv hu hv
  have hh := ((Form.poly hj.degree).times (P.coeff 8)⁻¹)
  rw [hj.top,inv_mul_cancel₀ ht.ne'] at hh
  refine ⟨_,hh,fun z => ?_⟩
  rw [hj.factor,Layout.U]
  field_simp
  ring

end
end SPR.N8.Five
