import SPR.N8.QuarticCost.Quote

/-!
# Decoding the four cleared inequalities
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

variable (W : Window)

theorem decode {f k t : ℝ} (hf : 1 ≤ f) (hl : f ≤ W.f)
    (hs : 0 < S W.M W.z f) (hk : 0 < k) (ht : 0 < t) (hk' : k ≤ 2)
    (hc : W.b ≤ k * (1 + W.O)) (hc' : W.b ≤ t * (1 + W.O)) (hz : W.H < W.Z)
    (hr : 1 + 3 * W.O < f * (1 + W.M) * (1 + W.O))
    (he : Check W.a W.J W.M W.O W.z f k t) : Nonempty (Quote W) := by
  let B := f*(1+W.M)
  let r := 1/B
  have hb : 1 < B := one_lt_mul_of_le_of_lt hf (lt_add_of_pos_right _ W.pm)
  have bp := zero_lt_one.trans hb
  have ho := add_pos zero_lt_one W.po
  have h₁ : B*main W r = F W.a W.J W.M W.O W.z f := by
    unfold main F Window.H r
    dsimp only
    field_simp
    unfold B
    ring
  have h₂ : B*slope W r = S W.M W.z f := by
    unfold slope S r
    field_simp
    unfold B
    ring
  obtain ⟨h₀,h₃,h₄,h₅,h₆,h₇⟩ := he
  refine ⟨⟨r,k,t,one_div_le_one_div_of_le bp (mul_le_mul_of_nonneg_right hl
    (add_pos zero_lt_one W.pm).le),(div_lt_one bp).mpr hb,
    pos_of_mul_pos_right (h₂.trans_gt hs) bp.le,hk,ht,hk',hc,hc',hz,?_,
    pos_of_mul_pos_right (h₁.trans_gt h₀) bp.le,?_,?_,?_⟩⟩
  · unfold r
    rw [div_mul_eq_mul_div,div_lt_iff₀ bp]
    unfold B
    linarith only [hr]
  · have hh : B*(1+W.O)*(main W r+slope W r*W.L+
        t*((1+W.O)*(1-r)-2*W.O^2/(1+W.O))) = Fs W.a W.J W.M W.O W.z f t := by
      unfold Fs
      rw [← h₁,← h₂]
      unfold Window.L Window.H r
      field_simp
      unfold B
      ring
    exact pos_of_mul_pos_right (hh.trans_gt h₃) (mul_pos bp ho).le
  · intro c h
    have hp : 0 < Fc W.a W.J W.M W.O W.z f k c := by rcases h with rfl|rfl <;> assumption
    have hh : B*W.L*(2*main W r+k*(2*(1+W.O)*(1-r)-c-(c+(1+W.z)*r*(1+W.O))*W.O/W.L)) =
        Fc W.a W.J W.M W.O W.z f k c := by
      dsimp only [Fc]
      rw [← h₁,← show W.L = 1+W.J+2*W.M-W.O from rfl]
      have := lp W
      unfold r
      field_simp
      unfold B
      ring
    exact pos_of_mul_pos_right (hh.trans_gt hp) (mul_pos bp (lp W)).le
  · intro c h
    have hp : 0 < Fp W.a W.J W.M W.O W.z f k c := by rcases h with rfl|rfl <;> assumption
    have hh : B*(main W r+2*slope W r*W.L+k*((1+W.O)*(1-r)-c)) =
        Fp W.a W.J W.M W.O W.z f k c := by
      dsimp only [Fp]
      rw [← h₁,← h₂]
      unfold Window.L Window.H r
      field_simp
      unfold B
      ring
    exact pos_of_mul_pos_right (hh.trans_gt hp) bp.le

end
end SPR.N8.QuarticCost
