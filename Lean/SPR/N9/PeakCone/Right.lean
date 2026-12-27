import SPR.N9.PeakCone.Window

/-!
# A universal multiplier at twice the distance to the last root
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Params
variable (P : Params)

def multiplier (b x : ℝ) := (1+P.a*x)^2 / (1-x*b/P.a)

theorem reversed_balance {x : ℝ} (hx : x*P.l = 1) (m : ℕ) :
    P.reward m P.l * (3*(5+x*den P.a P.e)*den P.a P.e^m) =
    probe m P.a P.e * (slope m P.e+x*bend m P.a P.e) := by
  have hp := P.pr m
  have h := (div_eq_iff hp.ne').mp (show
    P.reward m P.l * (3*(den P.a P.e+5*P.l)*den P.a P.e^m) / probe m P.a P.e =
      total m P.a P.e P.l by rw [mul_div_assoc]; exact P.balance m P.lp.le)
  unfold total at h
  linear_combination x*h +
    (probe m P.a P.e*slope m P.e-15*P.reward m P.l*den P.a P.e^m)*hx

theorem shifted_bound {m : ℕ} (hm : P.live m) (w : P.Window)
    {x : ℝ} (hx : x*P.l = 1) (hp : 0 < x) (hu : x < 1/10)
    {b : ℝ} (hb : b = P.reward m P.l - P.a^2) :
    4*P.a*x*(1+2*P.a*x)^2*(slope 4 P.e+x*bend 4 P.a P.e) ≤
      (1+2*x*slope 4 P.e)*(P.a-2*x*b) := by
  have hd : 0 < 3*(5+x*den P.a P.e)*den P.a P.e^m := by have := P.dz; positivity
  have h := outside hm.1 P.a1.le w.cap w.low w.high w.strip hp.le hu
  simp only [future,N,Nat.cast_one,Nat.cast_ofNat] at h
  rw [← P.reversed_balance hx m] at h
  apply le_of_mul_le_mul_right _ hd
  rw [hb]
  linarith only [h]

theorem slope4 (w : P.Window) : 0 < slope 4 P.e := by
  norm_num [slope,N]; linarith [w.high]

theorem positive4 {m : ℕ} (hm : P.live m)
    (hr : P.a^2 < P.reward m P.l) : 0 < total 4 P.a P.e P.l := by
  have ht := mul_pos ((sq_nonneg _).trans_lt hr) (P.fee_pos m P.lp.le)
  rw [P.balance _ P.lp.le] at ht
  obtain ⟨hm,hs⟩ := hm
  rcases hm with rfl | rfl | rfl <;> norm_num [total,bend,slope,N] at ht hs ⊢ <;>
    linarith [P.lp]

end Params

end
end SPR.N9.PeakCone
