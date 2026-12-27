import SPR.N9.Recover115.Gate

/-!
# The four-transfer head and a late envelope independent of d and x
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Fifth115
variable {D : Frame} (F : D.Fifth)

def upperPool (p : ℝ) := D.beforeD D.β * D.pool p F.v * D.g

theorem cost_pos {p : ℝ} (hn : D.ν < D.m) (hj : D.j < p) :
    0 < D.denomCost p D.τ := by
  have hh := D.pool_step D.ατ D.τx hn hj
  exact mul_pos (mul_pos (D.early_hold.pos.trans_le D.early_hold.early)
    (hh.1.trans_le hh.2)) (D.gp.trans D.first_credit)

theorem upper_pos {p : ℝ} (hn : D.ν < D.m) (hj : D.j < p) :
    0 < F.upperPool p := by
  have hh := D.pool_step F.av F.vx hn hj
  exact mul_pos (mul_pos (D.early_hold.pos.trans_le D.early_hold.late)
    (hh.1.trans_le hh.2)) D.gp

theorem major {p : ℝ} (hn : D.ν < D.m) (hj : D.j < p) :
    D.denomCost p D.x < F.upperPool p := by
  have hh := D.pool_step F.av F.vx hn hj
  have h := mul_le_mul D.early_hold.late hh.2 hh.1.le
    (D.early_hold.pos.trans_le D.early_hold.late).le
  exact (mul_lt_mul_of_pos_left D.middle_credit (mul_pos D.early_hold.pos hh.1)).trans_le
    (mul_le_mul_of_nonneg_right h D.gp.le)

def draw (p q : ℝ) :=
  (D.denomCost p D.τ / F.upperPool p) * ((F.v-D.τ)/(D.i-D.τ)) *
    ((D.β-D.τ)/(D.k-D.τ)) / (q-D.τ)

theorem draw_pos {p q : ℝ} (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    0 < F.draw p q := by
  exact div_pos (mul_pos (mul_pos (div_pos (cost_pos hn hj) (F.upper_pos hn hj))
    (div_pos (sub_pos.mpr F.tv) (sub_pos.mpr D.τi)))
    (div_pos (sub_pos.mpr D.τβ) (sub_pos.mpr D.τk)))
    (sub_pos.mpr (D.τj.trans (hj.trans hq)))

end
end SPR.N9.Twelve.Frame.Fifth
