import SPR.N9.Residues.Harvest

/-!
# Unscaled positions for the two endpoint amplitudes
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def raw (e : ℝ) := (e - L.a) / (L.q - e)

theorem x_eq (e : ℝ) : L.x e = L.scale * L.raw e := by
  rw [x,raw,mul_div_assoc]

theorem y_pos {e : ℝ} (h : L.a < e) (k : e < L.q) : 0 < L.raw e :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr k)

theorem y_mono {e t : ℝ} (h : t < e) (he : e < L.q) : L.raw t < L.raw e := by
  have hi := L.x_lt h he
  rw [L.x_eq,L.x_eq] at hi
  exact lt_of_mul_lt_mul_left hi L.scale_pos.le

theorem y_flip {e : ℝ} (hp : 0 < e) :
    L.flip.raw e⁻¹ = L.a / L.q / L.raw e := by
  change (e⁻¹ - L.q⁻¹) / (L.a⁻¹ - e⁻¹) = L.a / L.q / ((e - L.a) / (L.q - e))
  have := L.ap
  have := L.qp
  rw [show e⁻¹ - L.q⁻¹ = (L.q - e) / (L.q * e) by field_simp,
    show L.a⁻¹ - e⁻¹ = (e - L.a) / (L.a * e) by field_simp]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring_nf
  field_simp

theorem y_neg {e : ℝ} (he : e < L.q) : L.a - e = -(L.raw e) * (L.q - e) := by
  rw [raw,neg_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr he.ne'),neg_sub]

theorem yaη : 0 < L.raw L.η := L.y_pos (L.aρ.trans L.ρη) L.ηq
theorem yaρ : 0 < L.raw L.ρ := L.y_pos L.aρ (L.ρη.trans L.ηq)
theorem yab : 0 < L.raw L.b := L.y_pos L.ab L.bq
theorem yηξ : L.raw L.η < L.raw L.ξ := L.y_mono (L.ηb.trans L.bξ) L.ξq
theorem yηA : L.raw L.η < L.raw L.A := L.y_mono (L.ηb.trans L.bA) L.Aq
theorem yaA : 0 < L.raw L.A := L.yaη.trans L.yηA
theorem yac : 0 < L.raw L.c := L.y_pos (L.ab.trans L.bc) (L.cu.trans (L.uξ.trans L.ξq))
theorem yas : 0 < L.raw L.s := L.y_pos (L.ab.trans L.bs) L.sq
theorem yaπ : 0 < L.raw L.π := L.y_pos (L.ab.trans L.bπ) L.πq
theorem yaN : 0 < L.raw L.N := L.y_pos (L.ab.trans (L.bL₃.trans L.L₃N)) L.Nq
theorem yaW : 0 < L.raw L.W₄ :=
  L.y_pos (L.ab.trans (L.bl.trans (L.lm.trans (L.mn.trans L.nW₄)))) L.W₄q

end Row
end
end SPR.N9.Residues
