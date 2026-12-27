import SPR.N9.Pair115.Tail

/-!
# Weak roots two and four in the real terminal chord
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

theorem roots_ratio {R : ℝ[X]} (h : M.Tail R) {L : Twin.Pair}
    (he : ∀ t, R.eval (t + M.pivot) = M.fee true * L.val t) :
    L.val (M.r-M.ω)/(M.p-M.ω-(M.r-M.ω))/(M.q-M.ω-(M.r-M.ω)) <
      L.val (M.s-M.ω)/(M.p-M.ω-(M.s-M.ω))/(M.q-M.ω-(M.s-M.ω)) := by
  have form (t : ℝ) (ht : t < M.seven.t) :
      M.fee true*(L.val (t-M.zero-M.ω)/(M.p-M.ω-(t-M.zero-M.ω))/
        (M.q-M.ω-(t-M.zero-M.ω))) = h.kernel.value t := by
    rw [← mul_div_assoc,← mul_div_assoc,← he,
      show t-M.zero-M.ω+M.pivot=t by unfold pivot; ring,← h.normalized ht]
    unfold p q
    simp only [sub_sub_sub_cancel_right]
    have ht₁ := sub_pos.mpr ht
    have ht₂ := sub_pos.mpr (ht.trans M.order_pq)
    field_simp
  have hz := M.ok.mono 2 4 (by decide) (by decide) (by decide)
  have hx : M.D.w 4 < M.seven.t := M.sp₀
  apply (mul_lt_mul_iff_right₀ (M.fee_pos true)).mp
  unfold r s
  rw [form _ (hz.trans hx),form _ hx,← sub_pos,h.kernel.chord hz hx]
  exact mul_pos (sub_pos.mpr hz) (h.kernel.rise hz le_rfl hx)

theorem root_levy (L : Twin.Pair) :
    let D := M.moved L
    (1+(D.s-D.r)*D.levy (M.p-M.ω) (M.q-M.ω))*D.firstPart D.r < D.firstPart D.s := by
  obtain ⟨R,h⟩ := M.obtain_tail
  obtain ⟨P,hv,he⟩ := h.compare
  exact hv.gain_step (sub_lt_sub_right M.ny M.ω) (sub_lt_sub_right M.jp M.ω)
    (sub_lt_sub_right M.pq M.ω) (M.roots_ratio h he)

end
end SPR.N9.FreePin.Layout
