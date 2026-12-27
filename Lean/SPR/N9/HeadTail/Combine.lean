import SPR.N9.FreeCharge.Linear
import SPR.N9.ChordFree.Join

/-!
# The first and last secants of a single physical quadratic
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

theorem zx : M.z < M.x :=
  M.za.trans (M.aη.trans (M.ηπ.trans (M.πK.trans M.Kx)))

theorem xj : M.x < M.j :=
  M.xk.trans (M.kY.trans (M.Yγ.trans (M.γn.trans (M.ny.trans M.yj))))

theorem pq : M.p < M.q := sub_lt_sub_right M.order_pq _

theorem xp : M.x < M.p := M.xj.trans M.jp

theorem bound_x {R : ℝ[X]} (h : M.Tail R) {L : Twin.Pair}
    (he : ∀ t, R.eval (t + M.pivot) = M.fee true * L.val t) :
    (M.p-M.x)*(M.q-M.x) < L.val (M.x-M.ω) := by
  have hs : M.D.w 4 < M.five.t := M.five.left _ (by decide) (by decide)
  have hx : M.five.t < M.seven.t :=
    (M.five.right 7 (by decide) (by decide)).trans (M.seven.left 7 (by decide) (by decide))
  have hl := h.lower _ hs.le hx
  have h₀ := he (M.x-M.ω)
  rw [show M.x-M.ω+M.pivot = M.five.t by unfold x pivot; ring] at h₀
  rw [h₀] at hl
  unfold p q x
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  exact (mul_lt_mul_iff_right₀ (M.fee_pos true)).mp hl

theorem firstTrace {L : Twin.Pair} (hv : (M.moved L).Live) :
    L.val (M.z-M.ω) < (M.j-M.z)*(2*L.m-(M.x-M.ω)-(M.z-M.ω)) := by
  have h := hv.linear_trace (sub_lt_sub_right M.ny M.ω)
  change L.val (M.z-M.ω) < (M.j-M.ω-(M.z-M.ω))*(2*L.m-(M.x-M.ω)-(M.z-M.ω)) at h
  rwa [show M.j-M.ω-(M.z-M.ω) = M.j-M.z by ring] at h

end
end SPR.N9.FreePin.Layout
