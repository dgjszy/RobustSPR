import SPR.N9.Width115.Both

/-!
# Four late factors compared on arbitrary early secants
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

open Budget115

def rateSum (t u : ℝ) := price t u D.h D.d + price t u D.l D.j +
  price t u D.γ D.β + price t u D.δ D.ν

theorem rent_bill {t u : ℝ} (ht : t < u) (hu : u < D.d) :
    Bill t u D.rent (D.rateSum t u) := by
  have hb := hu.trans (D.dx.trans D.xβ)
  have hh := D.dx.trans (D.xβ.trans D.βh)
  have h₁ := Bill.down ht hu hh
  have h₂ := Bill.down ht (hu.trans (hh.trans (D.hm.trans D.mj))) (D.jδ.trans D.δl)
  have h₃ := Bill.down ht hb (D.βk.trans D.kγ)
  have h₄ := Bill.down ht (hu.trans (hh.trans D.hν)) D.νδ
  exact ((h₁.mul h₂).mul h₃).mul h₄

def cash (t : ℝ) := D.p*D.rent t

theorem cash_pos {t : ℝ} (ht : t < D.d) : 0 < D.cash t :=
  mul_pos D.pp (D.rent_bill (show t-1 < t by linarith) ht).last

theorem cash_step {t u : ℝ} (ht : t < u) (hu : u < D.d) :
    (1+(u-t)*D.rateSum t u)*D.cash u ≤ D.cash t := by
  rw [cash,cash,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (D.rent_bill ht hu).compare D.pp.le

theorem cash_falls {t u : ℝ} (ht : t < u) (hu : u < D.d) :
    D.cash u ≤ D.cash t := by
  refine le_trans ?_ (D.cash_step ht hu)
  exact le_mul_of_one_le_left (D.cash_pos hu).le
    (le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr ht).le (D.rent_bill ht hu).amount))

end
end SPR.N9.Twelve.Frame
