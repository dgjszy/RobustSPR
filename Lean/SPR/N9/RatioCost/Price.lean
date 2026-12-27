import SPR.N9.RatioCost.Fee
import SPR.N9.RatioCost.Transfer

/-!
# The same actual odd amplitude on both sides
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

abbrev tariff := Floor.Source.rate L.X₀ L.E₀
theorem tariff_lt : L.tariff * L.H₁.eval L.a < L.H.eval L.a := by
  have he := L.yu.trans L.UE
  rw [tariff,Floor.Source.rate,div_mul_eq_mul_div,div_lt_iff₀ he]
  have h := L.charge_lt
  rw [charge] at h
  linarith only [h]

theorem pos_tariff : 0 < L.tariff := by
  have he := L.yu.trans L.UE
  have hx := one_pos.trans L.cut.X1
  have hh : 0 < 1 - L.X₀ / L.E₀ := sub_pos.mpr ((div_lt_one he).mpr (L.XU.trans L.UE))
  rw [tariff,Floor.Source.rate,add_sub_assoc]
  exact div_pos (add_pos hx hh) he

theorem CV : L.V < L.C₀ := L.VX.trans L.cut.XC
theorem ZV : L.Z₀ < L.V := L.descending L.av L.vZ
theorem Zp : 0 < L.Z₀ := L.rising_Y (L.av.trans L.vZ)

def leftV := (L.σ - L.V) * L.feeV * L.tariff
def rightV := (L.C₀ - L.V) * (L.X₀ - L.V)
theorem sV : L.V < L.σ := L.spread.lower
theorem leftV_pos : 0 < L.leftV :=
  mul_pos (mul_pos (sub_pos.mpr L.sV) L.cost_reduction.1) L.pos_tariff
theorem rightV_pos : 0 < L.rightV := mul_pos (sub_pos.mpr L.CV) (sub_pos.mpr L.VX)

theorem atV :
    L.leftV * (L.V + L.beta) * (L.V - L.H₀) * (L.V - L.B₀) * L.V <
    L.rightV * (L.V + L.offset) * (L.V - L.D₀) * (L.V - L.Z₀) ^ 2 := by
  have hr := add_pos L.yv (L.offset_pos.trans L.beta_gt)
  have hh := sub_pos.mpr (L.descending L.av L.vh)
  have hb := sub_pos.mpr (L.descending L.av L.vB)
  have ht := mul_lt_mul_of_pos_left L.tariff_lt (mul_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr L.sV) L.cost_reduction.1) hr) hh) hb) L.yv)
  apply lt_of_mul_lt_mul_right _ L.H₁p.le
  unfold leftV rightV
  linarith only [L.paidV,ht]

/-- The exact secant remains at V even after bounding the three smooth factors at 1. -/
theorem smooth :
    L.leftV * (1 + L.beta) * (1 - L.H₀) * (1 - L.B₀) <
    L.rightV * (1 + L.offset) * (1 - L.D₀) * (1 - L.Z₀) ^ 2 :=
  RatioCost.transfer L.leftV_pos L.rightV_pos L.yv L.V1 L.Zp L.ZV L.B1' L.H1'
    L.DV L.offset_pos L.beta_gt L.actual_factor L.atV

end
end SPR.N9.Bend.Fan
