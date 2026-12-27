import SPR.N8.Bounds566.DistancePass
import SPR.N8.Bounds566.Derivative

/-!
# Uniform bounds on the fraction H/M near the singular corner
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem twice (h : Fits A b) : Hi b.twice (2 * A.M * A.X) := by
  simpa [Cell.twice, mul_assoc] using (h.M.mul h.X).times 2

theorem invDist (h : Fits A b) : Lo b.invDist (1 / A.distance) := by
  have hh := h.x.comp A.X1.le
  have hu := (h.X.comp A.X1.le).div (hh.add h.twice) (add_pos_of_pos_of_nonneg
    (sub_pos.mpr A.X1) h.twice.nn)
  apply (h.bend.to A.bend_low).best
  apply hu.to
  have ht := mul_lt_mul_of_pos_right A.distance_bound₂ (sub_pos.mpr A.X1)
  rw [add_mul, one_mul, div_mul_cancel₀ _ (sub_pos.mpr A.X1).ne'] at ht
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg (sub_pos.mpr A.X1) h.twice.nn) A.dp,
    one_mul, mul_comm]
  exact ht.le

theorem partialD (h : Fits A b) : Lo b.partialD (A.H / A.M) := by
  let v := val b.invDist
  have hv : 0 ≤ v := nn _
  have hn : v * A.distance ≤ 1 := (le_div_iff₀ A.dp).mp h.invDist.le
  have hu : Hi (4 * b.invDist + b.G) (4 * v + A.g) := by
    simpa [v] using ((Hi.self b.invDist).times 4).add h.G
  have hp := add_pos_of_nonneg_of_pos (by positivity : 0 ≤ 4 * v) A.gp
  apply ((Lo.self _).div hu hp).to
  rw [div_le_div_iff₀ hp A.Mp]
  have hm := (div_lt_iff₀ A.Hp).mp A.B4_simple
  change v * A.M ≤ _
  linarith only [mul_le_mul_of_nonneg_left hm.le hv,
    mul_le_mul_of_nonneg_left hn (mul_pos A.Hp A.gp).le]

theorem share (h : Fits A b) : Lo b.share (A.H / A.M) :=
  (h.partialD.best h.fourth).best ((h.k.div h.M A.Mp).to
    (div_le_div_of_nonneg_right A.KH.le A.Mp.le))

theorem updateH (h : Fits A b) : Fits A b.updateH := by
  have he := h.m.mul h.share
  rw [mul_div_cancel₀ _ A.Mp.ne'] at he
  exact { h with h := (h.h.best (h.k.to A.KH.le)).best he }

end Fits

end
end SPR.N8.Bounds566
