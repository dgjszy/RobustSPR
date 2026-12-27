import SPR.N9.Bend.FirstCost

/-!
# Odd width at the first two upper roots, including constant widths
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


theorem ηξ : L.η < L.ξ := L.ηb.trans L.bξ
theorem AB : L.A < L.B := L.Ad.trans (L.df.trans L.fB)
theorem Bh : L.B < L.h := L.Bg.trans L.gh
theorem hL : L.h < L.L₃ := L.hγ.trans L.γL₃
theorem Lo : L.L₃ < L.o := L.ok.upper true false (by decide)
theorem Ah : L.A < L.h := L.AB.trans L.Bh
theorem AL : L.A < L.L₃ := L.Ah.trans L.hL
theorem Ao : L.A < L.o := L.AL.trans L.Lo
theorem ξp : 0 < L.ξ := L.ap.trans L.aξ
theorem Ap : 0 < L.A := L.ξp.trans L.ξA

abbrev ν := L.H.coeff 4
theorem νp : 0 < L.ν := L.ok.top true false

def core (t : ℝ) := (t - L.η) * (L.B - t)
def latePart (t : ℝ) := (L.L₃ - t) * (L.o - t)

theorem odd_at {t : ℝ} (h : L.H₁.eval t = 0) :
    L.W.eval t = L.ν * L.core t * L.latePart t := by
  rw [W,Data.W,eval_sub,show (L.D.A true true).eval t = 0 from h,L.ok.edge_eval]
  change 0 - L.ν * ((t - L.η) * (t - L.B) * (t - L.L₃) * (t - L.o)) = _
  unfold core latePart
  ring

theorem odd_ξ : L.W.eval L.ξ = L.ν * L.core L.ξ * L.latePart L.ξ :=
  L.odd_at (L.ok.root true true 0)

theorem odd_A : L.W.eval L.A = L.ν * L.core L.A * L.latePart L.A :=
  L.odd_at (L.ok.root true true 1)

theorem late_p : 0 < L.latePart L.A := mul_pos (sub_pos.mpr L.AL) (sub_pos.mpr L.Ao)
theorem early_p : 0 < L.core L.ξ :=
  mul_pos (sub_pos.mpr L.ηξ) (sub_pos.mpr (L.ξA.trans L.AB))

theorem root_sum : L.ξ - L.η < L.B - L.A := by
  have hl : L.latePart L.A < L.latePart L.ξ :=
    mul_lt_mul (sub_lt_sub_left L.ξA _) (sub_lt_sub_left L.ξA _).le
      (sub_pos.mpr L.Ao) (sub_pos.mpr (L.ξA.trans L.AL)).le
  have hm : L.W.eval L.ξ ≤ L.W.eval L.A := L.ok.width_mono true L.ξp L.ξA.le
  rw [L.odd_ξ,L.odd_A] at hm
  have hu := (mul_lt_mul_of_pos_left hl (mul_pos L.νp L.early_p)).trans_le hm
  have hc := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right hu L.late_p.le) L.νp.le
  unfold core at hc
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr L.ξA).le
  linarith only [hc]

theorem inverse_cost : 1 / L.cut.X - 1 / L.cut.E < 1 / L.cut.B - 1 := by
  have inv (x) : 1 / L.Y x = (x - L.a) / (L.A - L.a) := by rw [Y,one_div,inv_div]
  change 1 / L.Y L.ξ - 1 / L.Y L.η < 1 / L.Y L.B - 1
  rw [inv,inv,inv]
  have hp := sub_pos.mpr L.aA
  field_simp
  linarith only [L.root_sum]

theorem fourth_power : L.W.eval L.A * L.ξ ^ 4 ≤ L.W.eval L.ξ * L.A ^ 4 := by
  have hd : L.W.natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (L.ok.edge true true) (L.ok.edge true false))
  have h := L.ok.flip.width_mono false (inv_pos.mpr L.Ap)
    (inv_anti₀ L.ξp L.ξA.le)
  rw [Data.flip_width] at h
  change (L.W.reflect 4).eval L.A⁻¹ ≤ (L.W.reflect 4).eval L.ξ⁻¹ at h
  rw [Windows.Data.inv_eval hd (inv_pos.mpr L.Ap),Windows.Data.inv_eval hd (inv_pos.mpr L.ξp),
    inv_inv,inv_inv] at h
  have hξ := L.ξp
  have hA := L.Ap
  field_simp at h
  linarith only [h]

end Fan

end
end SPR.N9.Bend

