import SPR.N9.WindowProof.Low
import SPR.N9.WindowProof.Swap

/-!
# Scale the two charges and the two - pole estimate

The unknown n appears only through the products y n and the square
of the sum of the square roots.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}
variable {l : WindowCalc.Low}

theorem gap_x (v : Data9) : (v.L - v.s) * v.x = v.V := by
  rw [sub_mul,v.Lx]
  rfl

theorem scaled_saving (v : Data9) :
    v.S = max 0 (1 - v.y * v.n / (v.V * (1 - v.x))) := by
  have ht : 1 - v.x = (v.L - 1) * v.x := by rw [sub_mul,v.Lx,one_mul]
  rw [LowWindow.Chart.S,← v.Dx,← gap_x,ht,mul_mul_mul_comm (v.L - v.s),
    ← sq, mul_div_mul_right _ _ (sq_pos_of_pos v.xp).ne']

theorem saved_length (v : Data9) : v.V * v.S = max 0 (v.V - v.y * v.n / (1 - v.x)) := by
  rw [scaled_saving,mul_max_of_nonneg _ _ v.Vp.le,mul_zero,mul_sub,mul_one,
    ← div_div,← mul_div_assoc,mul_div_cancel₀ _ v.Vp.ne']

theorem arc (h : Laws v) :
    v.t ≤ W₁ v + (1 - v.t) * (v.d * v.S / v.pair) := by
  have he : 1 - v.c * v.x = (v.L - v.c) * v.x := by rw [sub_mul,v.Lx]
  rw [W₁,← gap_x,he,mul_div_mul_right _ _ v.xp.ne']
  exact h.free.arc.le

def weight (v : Data9) := v.q * v.θ * (v.N * v.x)

theorem weight_le (h : Laws v) : weight v ≤ v.V * v.S := by
  rw [weight,← mul_assoc,← gap_x, mul_right_comm (v.L - v.s)]
  exact mul_le_mul_of_nonneg_right h.free.linear v.xp.le

theorem weight_sq (h : Laws v) : weight v * v.V ≤ PeakReserve.cost (v.V^2) (v.y * v.n) := by
  have hr := mul_le_mul_of_nonneg_right h.free.square (sq_nonneg v.x)
  have hp := v.Lp
  have he : PeakReserve.cost (((v.L - v.s) * v.x)^2) (v.D * v.x^2) =
      PeakReserve.cost ((v.L - v.s)^2) v.D * v.x^2 := by
    rw [mul_pow,LowWindow.Chart.x,one_div,inv_pow,← div_eq_mul_inv,
      ← div_eq_mul_inv,← div_eq_mul_inv]
    exact PeakReserve.homogeneous hp (sq_nonneg _) v.Dp.le
  rw [weight,← gap_x,← v.Dx,he]
  linarith only [hr]

theorem maxV_le (f : Ready c v) (hl : Lower l v) : v.V ≤ val (maxV c l) :=
  diff_upper unit.ge (prod_lower hl.sm f.x.le)

theorem save_upper (f : Ready c v) (hu : Higher u v) (hl : Lower l v) :
    v.S ≤ val (saving c u l) := by
  have ht := sub_pos.mpr v.xu
  have hd := prod_upper (maxV_le f hl) (diff_upper unit.ge f.x.le) ht.le
  rw [scaled_saving,saving,sub,unit]
  exact max_le_max le_rfl (sub_le_sub_left (ratio_lower (prod_lower f.y.le hu.n) hd
    (mul_pos v.Vp ht)) _)

theorem q_upper (f : Ready c v) (h : Laws v) (hu : Higher u v) (hl : Lower l v) :
    weight v ≤ val (budget c u l) := by
  have ha := prod_lower f.y.le hu.n
  have hv := maxV_le f hl
  have hp := v.Vp.trans_le hv
  apply upper_lo
  · refine (weight_le h).trans ?_
    rw [saved_length,sub]
    exact max_le_max le_rfl (sub_le_sub hv
      (ratio_lower ha (diff_upper unit.ge f.x.le) (sub_pos.mpr v.xu)))
  · apply (((le_div_iff₀ v.Vp).mpr (weight_sq h)).trans (larger v.Vp hv (v.y * v.n))).trans
    have he := mul_upper (maxV c l) (maxV c l)
    rw [← sq] at he
    exact ratio_upper (cost_at he ha) le_rfl hp

end SPR.N9.WindowProof
end
