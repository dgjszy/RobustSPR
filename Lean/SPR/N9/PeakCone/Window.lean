import SPR.N9.PeakCone.Price

/-!
# Any profitable monomial forces the same parameter window
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Params
variable (P : Params)

theorem unbounded {m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hi : 0 ≤ limit m P.a P.e)
    (h : 0 ≤ rising m P.a P.e ∨ 0 ≤ gap m P.a P.e 0) :
    P.reward m x ≤ P.a^2 := by
  apply P.gap_bound hx
  have h0 : 0 ≤ gap m P.a P.e 0 := by
    rcases h with hr | hg
    · convert add_nonneg (mul_nonneg P.dz.le hi) (mul_nonneg (P.pr m).le hr) using 1
      simp only [gap,limit,rising,total,N,Nat.cast_ofNat]
      ring
    · exact hg
  convert add_nonneg h0 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hx) hi) using 1
  simp only [gap,limit,total,N,Nat.cast_ofNat]
  ring

structure Window : Prop where
  low : 3/4 ≤ P.e
  high : P.e < 3
  cap : P.a < 2
  strip : P.e < 1 → P.a < 5/4
  gain : 2 < P.l

theorem lt_three {m : ℕ} (hm : P.live m) : P.e < 3 := by
  obtain ⟨hm,hd⟩ := hm
  rcases hm with rfl | rfl | rfl <;> norm_num [slope,N] at hd <;> linarith

theorem window {m : ℕ} (hm : P.live m) (hr : P.a^2 < P.reward m P.l) : P.Window := by
  have low : 3/4 ≤ P.e := by
    by_contra! h
    obtain ⟨hg,hi⟩ := small hm.1 P.a1.le P.ep.le h
    exact hr.not_ge (P.unbounded P.lp.le hi (.inr hg))
  have hs := increasing hm.1 P.a1.le low hm.2
  refine ⟨low,P.lt_three hm,?_,?_,?_⟩
  · by_contra! h
    exact hr.not_ge (P.unbounded P.lp.le (large hm.1 h low hm.2) (.inl hs))
  · intro he
    by_contra! h
    exact hr.not_ge (P.unbounded P.lp.le (narrow hm.1 h low he) (.inl hs))
  · by_contra! h
    exact hr.not_ge ((P.rise P.lp.le h hs).trans
      (P.gap_bound (by norm_num) (at_two hm.1 P.a1.le low hm.2)))


theorem ratio (m : ℕ) (x : ℝ) :
    P.fee (m+1) x * (den P.a P.e - 5) = P.fee m x * den P.a P.e := by
  have h : probe (m+1) P.a P.e = probe m P.a P.e * (den P.a P.e-5) := by
    simp only [probe,N,Nat.cast_ofNat,pow_succ,mul_assoc]
  have hp := P.pr m
  have hd := sub_pos.mpr P.dp
  simp only [fee,h,pow_succ]
  field_simp

theorem low_two (w : P.Window) (h : 0 < P.reward 2 10) :
    P.reward 2 10 ≤ P.reward 3 10 := by
  have hz : 10 ≤ den P.a P.e := by norm_num [den,N]; linarith [w.low,P.a1]
  have hf : P.fee 3 10 ≤ 2*P.fee 2 10 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr P.dp)
    rw [P.ratio 2]
    nlinarith [mul_nonneg (P.fee_pos 2 (by norm_num : (0:ℝ) ≤ 10)).le
      (sub_nonneg.mpr hz)]
  apply le_of_mul_le_mul_right _ (P.fee_pos 3 (by norm_num : (0:ℝ) ≤ 10))
  rw [P.balance 3 (by norm_num)]
  refine (mul_le_mul_of_nonneg_left hf h.le).trans ?_
  rw [mul_left_comm, P.balance 2 (by norm_num)]
  norm_num [total,bend,slope,N]
  nlinarith [P.ep,P.ap]

end Params

end
end SPR.N9.PeakCone
