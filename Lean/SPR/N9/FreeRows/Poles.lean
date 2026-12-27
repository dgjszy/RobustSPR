import SPR.N9.FreeRows.Rise

/-!
# Two strictly positive residues at the common weak poles
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem dh : V.d < V.h := V.d1.trans V.oneH
theorem hj : V.h < V.j := V.hy.trans V.yj
theorem jl : V.j < V.l := V.jp.trans (V.pq.trans V.ql)
theorem hl : V.h < V.l := V.hj.trans V.jl
theorem pl : V.p < V.l := V.pq.trans V.ql
theorem hP : V.h < V.p := V.hj.trans V.jp
theorem hQ : V.h < V.q := V.hP.trans V.pq
theorem nl : V.n < V.l := V.ny.trans V.yl

def firstMass := V.Y * V.l * (V.h - V.d) * (V.j - V.h) / (V.d * V.j * (V.l - V.h))
def lastMass := V.Y * V.h * (V.l - V.d) * (V.l - V.j) / (V.d * V.j * (V.l - V.h))
def slope := V.firstMass / ((V.h - V.p) * (V.h - V.q)) + V.lastMass / ((V.l - V.p) * (V.l - V.q))
def shift := (V.p - V.n) * (V.q + V.τ) / (V.n + V.τ)

theorem firstPos : 0 < V.firstMass :=
  div_pos (mul_pos (mul_pos (mul_pos V.Yp V.lp) (sub_pos.mpr V.dh))
    (sub_pos.mpr V.hj)) (mul_pos (mul_pos V.dp V.jpos) (sub_pos.mpr V.hl))

theorem lastPos : 0 < V.lastMass :=
  div_pos (mul_pos (mul_pos (mul_pos V.Yp V.hp) (sub_pos.mpr (V.dh.trans V.hl)))
    (sub_pos.mpr V.jl)) (mul_pos (mul_pos V.dp V.jpos) (sub_pos.mpr V.hl))

theorem shift_large : V.p - V.n < V.shift := by
  rw [shift,lt_div_iff₀ (add_pos V.n_pos V.τp)]
  exact mul_lt_mul_of_pos_left (add_lt_add_left (V.np'.trans V.pq) _) (sub_pos.mpr V.np')

theorem shift_pos : 0 < V.shift := (sub_pos.mpr V.np').trans V.shift_large

theorem m_eq {t : ℝ} (ht : 0 < t) (hh : V.h ≠ t) (hl : t < V.l) :
    V.M t = V.firstMass / (V.h - t) + V.lastMass / (V.l - t) := by
  have he := V.ep
  have ho := V.Op
  have hn := V.Np
  have hd := V.dp
  have hj := V.jpos
  have hh' := sub_ne_zero.mpr hh
  have hl' := sub_pos.mpr hl
  have hr := sub_pos.mpr V.hl
  unfold M J baseGain firstMass lastMass
  field_simp
  ring

theorem center_eq :
    V.center = V.firstMass / (V.h - V.p) + V.lastMass / (V.l - V.p) - V.shift * V.slope := by
  have h₁ := (sub_neg.mpr V.hP).ne
  have h₂ := (sub_neg.mpr V.hQ).ne
  have h₃ := sub_pos.mpr V.pl
  have h₄ := sub_pos.mpr V.ql
  have h₅ := sub_pos.mpr V.pq
  have hs : (V.M V.q - V.M V.p) / (V.q - V.p) = V.slope := by
    rw [V.m_eq V.pp V.hP.ne V.pl,V.m_eq V.qp V.hQ.ne V.ql]
    unfold slope
    field_simp
    ring
  rw [center,hs,V.m_eq V.pp V.hP.ne V.pl,shift]


end SPR.N9.FreeRate.View
end
