import SPR.N8.Far12.Factors

/-!
# Clearing the two margins without dividing by a contact weight
-/

namespace SPR.N8.Head12

noncomputable section

namespace Chart.Fits

variable {R : Frame} {C : Chart} (p : C.Fits R) (H : Valid R)
include p H

theorem hg : C.H = C.G * C.D := (div_mul_cancel₀ _ (p.dp H).ne').symm

theorem seq : C.S = C.N * C.D * R.capS C.G := by
  rw [S, p.teq H, p.ee, p.hg H, Frame.capS]
  ring

theorem sp : 0 < C.S := by
  rw [p.seq H]
  exact mul_pos (mul_pos p.Np (p.dp H)) (H.Sp.trans (H.capS_lt (p.gG H)))

theorem ceq : C.col = C.U * C.N * C.D * R.capC C.G := by
  rw [col, p.bq H, p.hg H, p.xeq H, Frame.capC]
  ring

theorem tq : C.T - C.Q = C.N * (R.t - R.q) := by rw [p.teq H, p.qe, mul_sub]
theorem tp : 0 < C.T - C.Q := by rw [p.tq H];exact mul_pos p.Np (sub_pos.mpr H.qt)

theorem feq : C.F =
    C.U * C.N ^ 5 * (R.X * R.V * (1 + R.t - R.q) * (R.t + R.q) * (4 + R.d)) := by
  rw [F, p.xeq H, p.ve, p.teq H, p.qe, p.leq H]
  ring

theorem fp : 0 < C.F := by
  rw [p.feq H]
  have hd := H.dp
  have h₁ := H.Xp
  have h₂ := H.Vp
  have h₃ := H.f_den
  have h₄ := H.tp
  have h₅ := H.qp
  have h₆ := p.Np
  have h₇ := p.Up
  positivity

theorem a_eq : C.A = C.U * C.D * C.F * (C.T - C.Q) * R.R₀' C.G := by
  have ht := sub_pos.mpr H.qt
  rw [A, p.teq H, p.ceq H, p.qe, Frame.R₀']
  field_simp

theorem a₁_eq : C.A₁ = C.U * C.D * C.F * R.R₁ 1 C.G := by
  have ht := add_pos H.tp H.qp
  have hf := H.f_den
  have hn := add_pos one_pos H.tp
  rw [A₁, Frame.R₁, mul_sub, mul_one]
  congr 1
  rw [debit, F, p.be, p.ieq H, p.seq H, p.qe, p.teq H, H.f_eq, Frame.ω]
  field_simp

end Chart.Fits

end
end SPR.N8.Head12
