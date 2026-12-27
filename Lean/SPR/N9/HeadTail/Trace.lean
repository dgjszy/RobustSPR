import SPR.N9.HeadTail.Combine
import SPR.N9.Twelve.Ray

/-!
# Strictly beyond the midpoint of the outermost pins
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

def axis (L : Twin.Pair) := 2*(L.m+M.ω)

theorem xTrace {L : Twin.Pair} (hv : (M.moved L).Live) :
    L.val (M.x-M.ω) < (M.j-M.x)*(M.axis L-M.x-M.z) := by
  have h := M.firstTrace hv
  unfold Twin.Pair.val Twin.quad axis at *
  linarith only [h]

theorem trace_window {R : ℝ[X]} (h : M.Tail R) {L : Twin.Pair}
    (hv : (M.moved L).Live) (he : ∀ t, R.eval (t+M.pivot) = M.fee true * L.val t) :
    (M.p-M.x)*(M.q-M.x) < (M.j-M.x)*(M.axis L-M.x-M.z) ∧
    M.z+M.q < M.axis L ∧ (L.m+M.ω-M.j)^2 < (M.j-M.x)*(M.j-M.z) := by
  have ht := M.xTrace hv
  have hb := (M.bound_x h he).trans ht
  refine ⟨hb,?_,?_⟩
  · have hp := sub_pos.mpr M.xj
    have hs := mul_lt_mul_of_pos_right (sub_lt_sub_right M.jp M.x)
      (sub_pos.mpr (M.xp.trans M.pq))
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hb,hs]
  have hh : (M.x-M.ω-L.m)^2 ≤ L.val (M.x-M.ω) := hv.square (M.x-M.ω)
  unfold axis at ht
  linarith only [ht,hh]

theorem bounds :
    ∃ (R : ℝ[X]) (L : Twin.Pair), M.Tail R ∧ (M.moved L).Live ∧
      (∀ t, R.eval (t+M.pivot) = M.fee true * L.val t) ∧
      (M.p-M.x)*(M.q-M.x) < (M.j-M.x)*(M.axis L-M.x-M.z) ∧
      M.z+M.q < M.axis L ∧ (L.m+M.ω-M.j)^2 < (M.j-M.x)*(M.j-M.z) := by
  obtain ⟨R,h⟩ := M.obtain_tail
  obtain ⟨L,hv,he⟩ := h.compare
  exact ⟨R,L,h,hv,he,M.trace_window h hv he⟩

end
end SPR.N9.FreePin.Layout
