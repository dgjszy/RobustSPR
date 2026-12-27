import SPR.N9.PeakJet.State

/-!
# Adding the linear increments one at a time
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

namespace State
variable {P : Params} {f : ℝ → ℝ} {a u : ℝ}

theorem step (h : State P f a u) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hl : c ≤ P.a) :
    State P (fun x => f x*(1+d*x/(1+c*x))) (a+d) (u+d*(a-c)) := by
  have hu : 0 ≤ d*(a-c) := mul_nonneg hd (by linarith [h.slope,P.ap])
  refine ⟨by linarith [h.slope],by linarith [h.curve],?_⟩
  intro x b hp hx hb
  have ht : u ≤ P.a^2+b := by linarith
  have hy := h.linear_bound hp hx ht hc hl
  rw [mul_add,mul_one,mul_div_assoc',mul_comm (f x),mul_div_assoc,mul_comm (d*x)]
  linarith only [h.future x b hp hx ht,mul_le_mul_of_nonneg_right hy (mul_nonneg hd hp.le)]

theorem squared (P : Params) :
    State P (fun x => (1+P.a*x)^2) (2*P.a) (P.a^2) := by
  refine ⟨le_rfl,le_rfl,?_⟩
  intro x b hp hx hb
  exact le_of_eq (by ring)

theorem quad (P : Params) {d q : ℝ} (hd : 0 < d) (hq : 0 ≤ q) :
    State P (fun x => (1+P.a*x)^2*(1+d*x/(1+x)+q*x^2/(1+x)^2))
      (2*P.a+d) (P.a^2+d*(2*P.a-1)+q) := by
  have h := (squared P).step hd.le zero_le_one P.a1.le
  refine ⟨h.slope,h.curve.trans (le_add_of_nonneg_right hq),?_⟩
  intro x b hp hx hb
  have hu : P.a^2+d*(2*P.a-1) ≤ P.a^2+b := by linarith
  have ht := h.future x b hp hx hu
  rw [one_mul] at ht
  have hm := (size (P := P) (show 0 ≤ b by linarith [h.curve]) hp hx).1
  have hy : q*x^2/(1+x)^2 ≤ q*x^2 :=
    div_le_self (by positivity) (by nlinarith [sq_nonneg x])
  have hz := mul_le_mul hm hy (by positivity) ((sq_nonneg _).trans hm)
  rw [mul_add]
  linarith only [ht,hz]

end State
end
end SPR.N9.PeakJet
