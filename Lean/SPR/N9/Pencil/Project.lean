import SPR.N9.Pencil.Inner
import SPR.N9.Variance.Projection

/-!
# Transport all four input inequalities with one common multiplier
-/

namespace SPR.N9.Pencil

noncomputable section

open Split

namespace Move

variable (M : Move) {x y : ℝ}

def multiplier : ℝ := M.p * M.m M.α * M.m M.r * M.m M.s / (M.m M.c * M.m M.ξ)

theorem ri : M.r ≤ 1 := (M.rb.trans M.bi).le
theorem si : M.s ≤ 1 := (M.sv.trans M.last).le
theorem ci : M.c ≤ 1 := (M.cu.trans M.ui).le

private theorem carry {x A D Q h r s : ℝ} (hx : x ≤ 1) (hq : 0 < Q) (hd : 0 ≤ D)
    (ht : M.cost x * h ≤ A) (he : Q * A * D ≤ r * s) :
    Q*h*(D/(M.m M.c * M.m x)) ≤ M.multiplier *
      (r/(M.m M.r*M.m x)*(s/(M.m M.s*M.m x))) := by
  have hp := M.cost_pos hx
  have hc := M.mp M.ci
  have hm := M.mp hx
  have h₁ := M.mp M.ri
  have h₂ := M.mp M.si
  have hh : Q * h * D * M.cost x ≤ r*s := by
    have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hq.le) hd
    linarith only [hi,he]
  have hk := div_le_div_of_nonneg_right hh (mul_pos hp (mul_pos hc hm)).le
  convert hk using 1
  · field_simp
  rw [multiplier,cost]
  field_simp [M.p0.ne',M.ma.ne',M.miξ.ne']

theorem project {Q : ℝ} (h : M.Reads Q) :
    Q * (M.p + M.S.bonus M.t) < M.multiplier := by
  rw [← M.bonus]
  apply Variance.common_price (r := M.hat M.r) (s := M.hat M.s) h.pos
    (M.hp M.bp M.bi.le) (M.mono M.bx M.S.L.lt.le) (M.mono M.pu M.ui.le)
    (M.mono M.uv M.last.le) (M.mono M.last le_rfl).le M.ppos M.cap_a (M.mono M.ab M.bi.le)
    M.S.χp.le M.S.χu.le (M.mono M.bc M.ci).le (M.mono M.cu M.ui.le).le
  · rw [M.diff M.mi_a.le M.ci,M.diff M.mi_a.le M.ri,M.diff M.mi_a.le M.si]
    exact M.carry M.mi_a.le h.pos (sub_nonneg.mpr (M.ab.trans M.bc).le) M.cost_A h.a
  · rw [M.diff M.bi.le M.ci,M.diff M.ri M.bi.le,M.diff M.bi.le M.si,
      mul_comm (M.m M.b) (M.m M.r)]
    exact M.carry M.bi.le h.pos (sub_nonneg.mpr M.bc.le) M.cost_B h.b
  · rw [M.diff M.ci M.ui.le,M.diff M.ri M.ui.le,M.diff M.ui.le M.si,
      mul_comm (M.m M.u) (M.m M.c),mul_comm (M.m M.u) (M.m M.r)]
    exact M.carry M.ui.le h.pos (sub_nonneg.mpr M.cu.le) M.cost_U h.u
  rw [M.diff M.ci M.last.le,M.diff M.ri M.last.le,M.diff M.si M.last.le,
    mul_comm (M.m M.v) (M.m M.c),mul_comm (M.m M.v) (M.m M.r),
    mul_comm (M.m M.v) (M.m M.s)]
  exact M.carry M.last.le h.pos (sub_nonneg.mpr (M.cu.trans M.uv).le) M.cost_V h.v

end Move
end
end SPR.N9.Pencil

