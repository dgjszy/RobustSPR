import SPR.N9.RatioCost.Read

/-!
# Strict fourth comparison without an extremal box
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Polynomial RatioCost
variable (L : Fan)

theorem read_root {x : ℝ} (hx : x < L.A) (hr : L.F₁.eval x = 0) :
    L.total (L.affine x) * (1 - L.affine x) =
      -(L.affine x - L.affine L.α) * (L.affine x - L.affine L.i) := by
  have hk := hx.trans (L.Av.trans (L.vd.trans (L.df.trans (L.fB.trans L.Bk))))
  apply mul_right_cancel₀ (mul_pos (pow_pos L.span_pos 2) (L.M_pos hk)).ne'
  have he : L.E.eval x = L.F₁.eval x - L.F.eval x := eval_sub _ _ _
  rw [L.total_read hx,he,hr,L.lower_read]
  ring

theorem read_a :
    (L.affine L.α * L.affine L.i + L.total 0) * L.norm = L.F₁.eval L.a := by
  have he : L.E.eval L.a = L.F₁.eval L.a - L.F.eval L.a := eval_sub _ _ _
  have h := L.total_read L.aA
  rw [he,L.lower_read,L.affine_zero] at h
  unfold norm
  linarith only [h]

theorem vK : L.v < L.k := L.vd.trans (L.df.trans (L.fB.trans L.Bk))
theorem uv' : 1 < L.affine L.v := L.affine_one.symm.trans_lt (L.affine_inc L.Av)
theorem aF : 0 < L.F₁.eval L.a := L.ok.first false true L.aρ

/-- The two parts of (1611), retaining the original scale and both actual even roots. -/
theorem actual_pair :
    L.F₁.eval L.a ≤ L.bill.m * L.norm ∧
    (L.affine L.v - L.bill.b + L.bill.e) * (L.affine L.v - 1) *
      (L.span ^ 2 * L.M L.v) < L.F.eval L.v := by
  have h₁ := L.read_root (L.ρπ.trans L.πA) (L.ok.root false true 0)
  have h₂ := L.read_root L.πA (L.ok.root false true 1)
  obtain ⟨ha,hv⟩ := L.bill.both
    ((L.affine_inc (L.αρ.trans (L.ρπ.trans L.πA))).trans_eq L.affine_one)
    ((L.affine_inc L.iA).trans_eq L.affine_one)
    L.uv' L.total_below h₁ h₂
  rw [← L.read_a,L.lower_read]
  exact ⟨mul_le_mul_of_nonneg_right ha L.norm_pos.le,
    mul_lt_mul_of_pos_right hv (mul_pos (pow_pos L.span_pos 2) (L.M_pos L.vK))⟩

def due := (L.affine L.v - L.bill.b + L.bill.e) * (L.affine L.v - 1)

theorem due_pos : 0 < L.due :=
  mul_pos (add_pos (sub_pos.mpr
    (L.bill.lt.trans (L.bill.p1.trans L.uv'))) L.bill.ep) (sub_pos.mpr L.uv')

/-- The cleared bound uses the physical factors M(a) and M(v), never a ratio of widths. -/
theorem actual_bill :
    L.F₁.eval L.a * L.due * L.M L.v < L.bill.m * L.F.eval L.v * L.M L.a := by
  have h₁ := mul_le_mul_of_nonneg_right L.actual_pair.1 (mul_pos L.due_pos (L.M_pos L.vK)).le
  have h₂ := mul_lt_mul_of_pos_left L.actual_pair.2 (mul_pos L.bill.pos (L.M_pos L.aK))
  unfold norm due at *
  linarith only [h₁,h₂]

end
end SPR.N9.Bend.Fan
