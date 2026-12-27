import SPR.N9.DoubleFour.Small
import SPR.N9.DoubleFour.Weighted
import SPR.N9.DoubleFour.Peak
import SPR.N9.DoubleFour.Numerator

/-!
# Combining the two secants and the first contact without a split table
-/

namespace SPR.N9.DoubleFour

noncomputable section


private theorem normalize {T p r κ : ℝ} (ht : 0 < T) (hp : 0 < p) (hr : 0 < r)
    (hk : 0 < κ) :
    let B := p*T
    let U := p*r*T
    let V := T/(κ*r)
    T^2*(1/(U*V)-2/((U+T)*(V+T))-2/((U+B)*(V+B))) = κ/p*balance p r κ := by
  dsimp only [balance]
  field_simp
  ring

namespace Window
variable (F : Window)

theorem charged : F.T^2 * (1/(F.U*F.V)-2/((F.U+F.T)*(F.V+F.T))-
    2/((F.U+F.B)*(F.V+F.B))) < fee F.T := by
  have h₁ := two_right F.uv F.vd F.above_half F.ss
  have h₂ : F.T^2 * (9/(4*F.C^2)) ≤ 9/16*(1-F.T)^2 := by
    have h := pow_le_pow_left₀ (div_pos (mul_pos (by norm_num) F.tp) F.cp).le F.strong.le 2
    have := F.cp
    field_simp at h ⊢
    linarith only [h]
  have h₃ := mul_lt_mul_of_pos_left F.diff (pow_pos F.tp 2)
  unfold fee
  linarith only [h₃,h₂,mul_lt_mul_of_pos_left h₁ (pow_pos F.tp 2)]

include F in
/-- The 44 chord is incompatible with the six contacts in either chart. -/
theorem impossible : False := by
  let p := F.B / F.T
  let r := F.T / F.M
  have hp : 0 < p := div_pos F.bp F.tp
  have hr : 0 < r := div_pos F.tp F.mp
  have ht : p < 1 := (div_lt_one F.tp).mpr F.bt
  have hs : r < 1 := (div_lt_one F.mp).mpr (F.ratio_lt F.not_large)
  have hb : p*F.T = F.B := div_mul_cancel₀ _ F.tp.ne'
  have hu : p*r*F.T = F.U := by
    apply (mul_left_cancel₀ F.mp.ne')
    rw [← F.product,mul_right_comm p,hb,mul_left_comm,show F.M*r = F.T by
      exact mul_div_cancel₀ _ F.mp.ne',mul_comm]
  have hv : F.T/(F.κ*r) = F.V := by
    rw [div_eq_iff (mul_pos F.κp hr).ne',← mul_assoc,mul_comm F.V]
    exact (mul_div_cancel₀ _ F.mp.ne').symm
  have hk : 9/4 < F.κ := by
    nlinarith only [F.above_half,F.kp,sq_nonneg (F.s-1/2)]
  have he : F.T*(1+p+p*r) < 1 := by
    rw [mul_comm,add_mul,add_mul,one_mul,hb,hu]
    exact F.sum
  have h := normalize F.tp hp hr F.κp
  dsimp only at h
  rw [hb,hu,hv] at h
  exact not_lt_of_ge (middle hp ht hr hs hk F.tp he).le (h.symm.trans_lt F.charged)

end Window

end
end SPR.N9.DoubleFour

