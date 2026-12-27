import SPR.N8.Stack.Tilt

/-!
# Transferring weighted comparisons to the early quadratic
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

theorem positive {t : ℝ} (ht : t ≤ A.d) : 0 < Q A t :=
  mul_pos (sub_pos.mpr (ht.trans_lt A.dN)) (sub_pos.mpr (ht.trans_lt (A.dN.trans A.Nn)))

theorem carry {t u a b : ℝ} (hm : A.b < P.R.m) (ht : 0 < t) (htu : t < u)
    (hu : u ≤ A.d) (ha : 0 < a) :
    ∃ k : ℝ, 0 < k ∧ P.g t * a ≤ k * (A.g t * a) ∧ k * (A.g u * b) = P.g u * b := by
  have hz := htu.le.trans hu
  have hs := P.pos hm hu
  have hp := P.pos hm hz
  have hx := (P.earlier hm htu hu).le
  have h₁ := P.amount ht (hz.trans_lt A.dN)
  have h₂ := P.amount (ht.trans htu) (hu.trans_lt A.dN)
  have h₃ := div_nonneg (P.L.nn ht.le) ht.le
  change 0 ≤ P.g t at h₃
  refine ⟨Q A u/P.R.val u,div_pos (positive hu) hs,?_,?_⟩
  · field_simp
    apply le_of_mul_le_mul_left _ (positive hz)
    linarith only [congrArg (fun x => Q A u*x) h₁,mul_le_mul_of_nonneg_left hx h₃]
  · rw [← mul_assoc,div_mul_eq_mul_div,mul_comm _ (A.g u),h₂,mul_div_cancel_right₀ _ hs.ne']

theorem first {a b : ℝ} (hm : A.b < P.R.m) (ha : 0 < a)
    (h : A.g A.a * a < A.g A.b * b) : P.g A.a * a < P.g A.b * b := by
  obtain ⟨k,hk,h₁,h₂⟩ := P.carry (b := b) hm A.ap A.ab A.bd.le ha
  exact h₁.trans_lt ((mul_lt_mul_of_pos_left h hk).trans_eq h₂)

theorem odd_order (hm : A.b < P.R.m) (hh : A.a - A.e ≤ A.s - A.b) :
    P.g A.e * (A.u - A.e) ≤ P.g A.s * (A.u - A.s) := by
  obtain ⟨k,hk,h₁,h₂⟩ := P.carry (b := A.u-A.s) hm A.ep A.es A.sd.le
    (sub_pos.mpr (A.es.trans A.su))
  exact h₁.trans ((mul_le_mul_of_nonneg_left (A.odd_order hh) hk.le).trans_eq h₂)

theorem deposit (hm : A.b < P.R.m) : A.mass ≤ P.L.p := by
  have h₁ := A.Np
  have h₂ := A.np
  have hc := A.pos
  unfold Central.Data.mass P₀ U J
  rw [P.factor]
  simp only [Pair.val,quad,mul_zero,sub_zero]
  field_simp
  linarith only [mul_lt_mul_of_pos_left (P.small₀ hm) P.L.pp]

theorem step {i j : ℝ} (ha : 0 < i) (hb : i < j) (_ : j ≤ A.d) :
    P.g j - P.g i ≤ (j - i) * (1 - P.L.p / (i * j)) := by
  have hp := ha.trans hb
  unfold g
  field_simp
  linarith only [P.L.chord i j]

end Slice

end
end SPR.N8.Stack
