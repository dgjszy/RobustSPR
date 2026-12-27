import SPR.N9.Twelve.Trace

/-!
# Three prescribed double zeros leave a monic quadratic
-/
namespace SPR.N9.Twelve
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound

open SPR.N8.Early

theorem three {P : ℝ[X]} {a b m : ℝ} (hp : Ray P) (hd : P.natDegree ≤ 8)
    (ht : 0 < P.coeff 8) (h₁ : 0 < a) (h₂ : a < b) (h₃ : b < m)
    (ha : P.eval a = 0) (hb : P.eval b = 0) (hm : P.eval m = 0) :
    ∃ L : Twin.Pair, ∀ t, P.eval t = P.coeff 8 *
      (L.val t*(t-a)^2*(t-b)^2*(t-m)^2) := by
  obtain ⟨J,hj⟩ := Head.extract hp hd (h₁.trans h₂) h₃ hb hm
  have hz : J.eval a = 0 := by
    rw [hj.factor] at ha
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right
      (sq_pos_of_pos (sub_pos.mpr h₂)).ne')).resolve_right
      (sq_pos_of_pos (sub_pos.mpr (h₂.trans h₃))).ne'
  obtain ⟨R,hr,hrd,hf,_⟩ := hj.ray.remove h₁ hz
  have dh := hj.degree
  have hd' : R.natDegree ≤ 2 := by omega
  have he : J = R*(C a-X)^2 := by
    apply Polynomial.funext
    intro z
    simp [hf]
  have hs : P.coeff 8 = R.coeff 2 := by
    rw [← hj.top,he,show 4 = 2+2 by rfl,coeff_mul_add_eq_of_natDegree_le hd'
      (show ((C a-X)^2).natDegree ≤ 2 by compute_degree)]
    simp [sq,sub_mul,mul_sub]
  obtain ⟨L,he⟩ := SPR.N8.Twin.two hd' (hs ▸ ht) hr
  refine ⟨L,fun z => ?_⟩
  rw [hj.factor,hf,he,hs]
  ring

end
end SPR.N9.Twelve
