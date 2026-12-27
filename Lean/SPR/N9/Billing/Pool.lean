import SPR.N9.Billing.Site

/-!
# Ten positive weights from five paired poles
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


abbrev I := Fin 5 × Bool
abbrev A (i : Fin 5) := S.R.S i

def σ (i : I) := 1 / ((S.A i.1).p - S.a)
def τ (i : I) := if i.2 then 1 / ((S.A i.1).q - S.a) else 0

def weight (i : I) := if i.2 then
    (S.A i.1).b * ((S.A i.1).q - S.L.s) / (((S.A i.1).p - S.a) * ((S.A i.1).q - S.a)) / S.g₀
  else (S.A i.1).pay S.L.s / ((S.A i.1).p - S.a) / S.g₀

def high (x : ℝ) := ∑ i, S.weight i / ((1 - x * S.σ i) * (1 - x * S.τ i))

theorem ph (i : Fin 5) : S.a < (S.A i).p := S.L.ak.trans_le (S.A i).kp
theorem qh (i : Fin 5) : S.a < (S.A i).q := S.L.ah.trans_le (S.A i).hq

theorem σp (i : I) : 0 < S.σ i := one_div_pos.mpr (sub_pos.mpr (S.ph _))
theorem σK (i : I) : S.σ i ≤ S.K := one_div_le_one_div_of_le (sub_pos.mpr S.L.ak)
  (sub_le_sub_right (S.A i.1).kp _)
theorem τn (i : I) : 0 ≤ S.τ i := by
  rw [τ]
  split
  · exact (one_div_pos.mpr (sub_pos.mpr (S.qh _))).le
  exact le_rfl
theorem τH (i : I) : S.τ i ≤ S.H := by
  rw [τ]
  split
  · exact one_div_le_one_div_of_le (sub_pos.mpr S.L.ah) (sub_le_sub_right (S.A i.1).hq _)
  exact S.Hp.le

theorem weight_pos (i : I) : 0 < S.weight i := by
  have hp := sub_pos.mpr (S.ph i.1)
  have hq := sub_pos.mpr (S.qh i.1)
  have hs := sub_pos.mpr ((S.L.sv.trans S.L.vh).trans_le (S.A i.1).hq)
  have he := (S.A i.1).pay_gt S.L.su
  rw [weight]
  split
  · exact div_pos (div_pos (mul_pos (S.A i.1).bp hs) (mul_pos hp hq)) S.gp
  exact div_pos (div_pos (he.1.trans he.2) hp) S.gp

theorem high_eq {y : ℝ} (hy : y < S.L.k) :
    S.high (y - S.a) = S.R.help y / S.g₀ := by
  rw [high,Fintype.sum_prod_type,Frame.Resolution.help,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ := sub_pos.mpr (S.ph i)
  have h₂ := sub_pos.mpr (S.qh i)
  have h₃ : 1 - (y - S.a) * (1 / ((S.A i).p - S.a)) = ((S.A i).p - y) / ((S.A i).p - S.a) := by
    field_simp
    ring
  have h₄ : 1 - (y - S.a) * (1 / ((S.A i).q - S.a)) = ((S.A i).q - y) / ((S.A i).q - S.a) := by
    field_simp
    ring
  have h₅ := sub_pos.mpr (hy.trans_le (S.A i).kp)
  have h₆ := sub_pos.mpr ((hy.trans S.L.kh).trans_le (S.A i).hq)
  have h₇ := S.gp
  simp only [Fintype.sum_bool,weight,τ,σ,ite_true,Bool.false_eq_true,ite_false,
    h₃,h₄,mul_zero,sub_zero,mul_one,Atom.help]
  field_simp
  ring

end Site

end
end SPR.N9.Billing

