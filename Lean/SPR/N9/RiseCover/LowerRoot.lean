import SPR.N9.RiseCover.Inside
import SPR.N9.FifthGain.Quarter

/-!
# Iterated bounds on the first true even root and the relative pole

Start from the strict cap of two. Each improvement uses a lower bound
on the same root, then the square and straight estimates at the same
second pole. No convergence or limit of the iteration is used.
-/

noncomputable section
namespace SPR.N9.RiseCover.Inside
open FifthGain
variable {s : State} {b : Cell ℝ} (h : Inside s b)
include h

theorem root_le {C : ℝ} (hc : s.c ≤ C) : b.root C ≤ s.r := by
  have hp := s.cp.trans_le hc
  have ht : b.p < C := by
    apply h.lo.trans_lt
    apply lt_of_mul_lt_mul_right _ s.ep.le
    linarith only [s.cost,mul_le_mul_of_nonneg_right hc s.ep.le,
      mul_pos s.pp (add_pos (sub_pos.mpr s.ei) s.dp)]
  rw [Cell.root,max_le_iff,sub_le_iff_le_add,div_le_iff₀ hp]
  refine ⟨s.rp.le,?_⟩
  linarith only [s.root,mul_nonneg (sub_nonneg.mpr h.lo) (add_pos one_pos s.dp).le,
    mul_nonneg (sub_nonneg.mpr hc) (add_pos s.rp s.dp).le,
    mul_pos (sub_pos.mpr ht) (sub_pos.mpr h.dM)]

theorem weight_le {r : ℝ} (hr : r ≤ s.r) : s.g ≤ b.weight r := by
  have hy := h.y_low.trans s.yp
  have ha : 1 < 2 - b.p - r := by linarith only [s.total,h.lo,hr]
  have hp : 0 < 2 - s.p - s.r + s.y := by linarith only [s.total,s.yp']
  have hq := pow_le_pow_left₀ hp.le
    (show 2 - s.p - s.r + s.y ≤ 2 - b.p - r + s.y by linarith only [h.lo,hr]) 2
  apply le_min
  · rw [le_div_iff₀ h.y_pos]
    exact (mul_le_mul_of_nonneg_left hy.le s.gp.le).trans s.straight
  rw [le_div_iff₀ (mul_pos (by norm_num) h.y_pos)]
  apply le_of_mul_le_mul_right _ s.yp'
  linarith only [mul_le_mul_of_nonneg_right (s.square.trans hq) h.y_pos.le,
    square_decreasing ha h.y_pos hy.le s.yu]

theorem improve {C : ℝ} (hc : s.c ≤ C) : s.c ≤ b.improve C := by
  have hw := h.weight_le (h.root_le hc)
  have ht := mul_le_mul h.slack_le hw s.gp.le (s.tp.le.trans h.slack_le)
  exact le_min s.cu.le (by linarith only [s.pole,ht,h.lo])

theorem root_cap : b.R ≤ s.r := h.root_le (h.improve (h.improve s.cu.le))

theorem c_cap : s.c ≤ b.C := h.improve (h.improve (h.improve s.cu.le))

end SPR.N9.RiseCover.Inside
end
