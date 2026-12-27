import SPR.N9.Residues.Volume
import SPR.N9.Residues.Amplitude

/-!
# Unconditional amplitude bound in either physical orientation
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

/-- Written with unscaled roots so that the four powers in the reversal cancel. -/
def amp := L.raw L.s * L.raw L.π * L.raw L.ρ * L.raw L.N * L.raw L.W₄ *
  L.H₁.eval L.q / (L.raw L.c * L.H.eval L.a)

theorem amp_pos : 0 < L.amp :=
  div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos L.yas L.yaπ) L.yaρ) L.yaN)
    L.yaW) L.Hq_pos) (mul_pos L.yac L.Ha_pos)

theorem amp_est :
    L.amp < L.x L.ρ / L.x L.η * (L.x L.s * L.x L.π / L.x L.c) /
      (1 + L.x L.ξ - L.x L.η) := by
  have ha : L.scale * L.raw L.A = 1 := (L.x_eq L.A).symm.trans L.x_A
  have h := unit_cut L.scale_pos ha L.yaη L.Ha_pos
    L.yas L.yaπ L.yaρ L.yac L.volume L.yηξ
  simp only [x_eq,mul_div_mul_left _ _ L.scale_pos.ne']
  exact h

theorem Z_small : L.Z < 1 - L.x L.b := by
  have h := L.xb1.trans L.x1d
  have k : 0 < rate (L.x L.b) (L.x L.d) := one_div_pos.mpr (sub_pos.mpr h)
  have t : 0 < rate (L.x L.b) (L.x L.B) :=
    one_div_pos.mpr (sub_pos.mpr (h.trans L.xdB))
  have j : 1 / (1 - L.x L.b) < L.cost (L.x L.b) :=
    lt_of_lt_of_le (lt_add_of_pos_right _ k)
      (le_add_of_nonneg_right (mul_pos (zero_lt_one.trans L.weight_one) t).le)
  have e := one_div_lt_one_div_of_lt (one_div_pos.mpr (sub_pos.mpr L.xb1)) j
  rwa [one_div_one_div] at e

theorem amp_limit :
    L.amp < L.x L.ρ / L.x L.η * (L.x L.ξ + L.Z) / (1 + L.x L.ξ - L.x L.η) := by
  have hd : 0 < 1 + L.x L.ξ - L.x L.η := by linarith only [L.xηb,L.xbξ]
  exact L.amp_est.trans (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left L.cut_product
    (div_pos L.xρp L.xηp)) hd)

/-- Neither side needs the preferred gain hypothesis. -/
theorem amp_one : L.amp < 1 := by
  have hd : 0 < 1 + L.x L.ξ - L.x L.η := by linarith only [L.xηb,L.xbξ]
  refine L.amp_limit.trans ((div_lt_one hd).mpr ?_)
  have ht := mul_lt_mul_of_pos_right ((div_lt_one L.xηp).mpr L.xρη)
    (add_pos L.xξp L.Z_pos)
  linarith only [ht,L.Z_small,L.xηb]

end Row
end
end SPR.N9.Residues
