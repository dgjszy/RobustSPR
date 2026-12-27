import SPR.N9.InsideLine.Interior

/-!
# Both interior prices on the original upper residual

The actual leading factor of the true upper even part cancels at the end.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 Twelve

variable (C : Chart) {hs : C.row = 6} {L : Twin.Pair}

def innerLeg (t : ℝ) := (t - C.r) * (C.s - t) * (C.h - t) * (C.l - t)
def initialLeg := (C.r - C.τ) * (C.s - C.τ) * (C.h - C.τ) * (C.l - C.τ)

theorem inside_at (hu : C.Upper hs L) {t : ℝ} (ht : t = C.a ∨ t = C.b) :
    C.initialLeg * L.val t < C.innerLeg t * L.val C.τ := by
  obtain ⟨N, hn⟩ := C.lowerFactor
  let D := C.pricing hs L N hu hn
  have ha : C.a ≤ t := by rcases ht with rfl | rfl; exacts [le_rfl, C.ab.le]
  have hb : t ≤ C.b := by rcases ht with rfl | rfl; exacts [C.ab.le, le_rfl]
  have he : D.U t = 0 := by
    change (t - C.a) * (t - C.b) * (t - C.m) = 0
    rcases ht with h|h <;> simp [h]
  have hx : D.X C.τ = C.initialLeg := by
    change (C.τ - C.r) * (C.τ - C.s) * (C.τ - C.h) * (C.τ - C.l) = _
    unfold initialLeg
    ring
  have ht' : D.X t = -C.innerLeg t := by
    change (t - C.r) * (t - C.s) * (t - C.h) * (t - C.l) = _
    unfold innerLeg
    ring
  have bt := hb.trans_lt (C.bc.trans (C.cw.trans C.ws))
  have hn' : 0 < C.innerLeg t :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr (C.ra.trans_le ha)) (sub_pos.mpr bt))
      (sub_pos.mpr (bt.trans (C.sd.trans C.dh))))
      (sub_pos.mpr (bt.trans (C.sj.trans (C.jp.trans C.pl))))
  have hτ := C.τa.trans_le ha
  have hp : 0 < D.X D.τ := hx.trans_gt C.light
  have hv : D.X t < 0 := ht'.trans_lt (neg_neg_of_pos hn')
  have h := D.interior hτ (bt.trans (C.sd.trans C.dx)) he hp hv
    ((C.width true).mono C.τp.le hτ.le)
  change D.X C.τ * (C.lead true true * L.val t) < -D.X t * (C.lead true true * L.val C.τ) at h
  rw [hx, ht', neg_neg, mul_left_comm, mul_left_comm (C.innerLeg t)] at h
  exact lt_of_mul_lt_mul_left h (C.lp _ _).le

theorem inside_two (hs : C.row = 6) :
    ∃ L : Twin.Pair, C.Upper hs L ∧ (C.capture hs L).Live ∧
      C.initialLeg * L.val C.a < C.innerLeg C.a * L.val C.τ ∧
      C.initialLeg * L.val C.b < C.innerLeg C.b * L.val C.τ := by
  obtain ⟨L, h, hu⟩ := C.real_live hs
  have he : C.Upper hs L := hu
  exact ⟨L, he, h, C.inside_at he (Or.inl rfl), C.inside_at he (Or.inr rfl)⟩

end
end SPR.N9.Pole44.Chart
