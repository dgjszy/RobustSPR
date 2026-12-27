import SPR.N8.Chord.Coordinates

/-!
# Paired root-distance estimates

At a,b the same upper-even lower-odd spectrum vanishes. Pair the two
inside roots in reverse order and the exterior roots in forward order.
For a change of endpoint keep the stronger bound N < z.
-/

namespace SPR.N8.Back

noncomputable section

namespace Layout

variable (V : Layout)

/-- Ratio at the last upper bound for the odd coordinate. -/
def anchor := if V.switched then V.Y else V.L

/-- The product of the first two even ratios divided by the zero ratio. -/
def q := V.B*V.S/V.A

/-- The excess ratio of the first contact over the origin. -/
def p := V.T/V.A

/-- Inverse scale at the origin. -/
def invA := 1/V.A

theorem Ap_eq : V.A * V.p = V.T := mul_div_cancel₀ _ V.Ap.ne'
theorem Aq_eq : V.A * V.q = V.B * V.S := mul_div_cancel₀ _ V.Ap.ne'
theorem Ai_eq : V.A * V.invA = 1 := mul_div_cancel₀ _ V.Ap.ne'
theorem pp : 0 < V.p := div_pos V.Tp V.Ap
theorem p1 : 1 < V.p := (one_lt_div V.Ap).mpr V.AT
theorem qp : 0 < V.q := div_pos (mul_pos V.Bp V.Sp) V.Ap
theorem lp : 0 < V.invA := one_div_pos.mpr V.Ap
theorem l1 : V.invA < 1 := (div_lt_one V.Ap).mpr V.oneA
theorem anchorL : V.anchor ≤ V.L := by
  unfold anchor
  split
  · exact V.YL.le
  · exact le_rfl
theorem anchorN : V.dist V.N ≤ V.anchor := by
  have hn := V.bg.trans V.gn
  unfold anchor
  split
  · next h => exact (V.far_lt hn (V.zn h).1).le
  · exact Chord.right V.ab hn V.nl

end Layout

namespace Physical

variable (P : Physical)

theorem paired_bound :
    P.q * P.H * P.L * P.G < P.X * P.K * P.anchor := by
  let f := P.dist
  have hf (x) : 0 ≤ f x := Chord.dist_nonneg _ _ _
  have hp : 0 < f P.ρ :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr (P.re.trans P.eb).ne'))
      (abs_pos.mpr (sub_ne_zero.mpr P.ar.ne))
  have hg := P.Gp
  have h₁ : f P.c ≤ f P.f := Chord.right P.ab P.bc P.cf
  have h₂ : f P.j ≤ f P.δ := Chord.right P.ab (P.bg.trans_le P.gj) P.jd
  have h₃ : f P.η ≤ f P.ρ := Chord.inside P.ar P.re.le P.eb
  have h₄ : f P.d < P.X := P.far_lt (P.bs.trans P.sd) P.dx
  have h₅ : f P.β ≤ P.K := (P.far_lt (P.bx.trans P.xb) P.bk).le
  have h₆ := P.anchorN
  have cp := P.pos_far P.bc
  have jp := P.pos_far (P.bg.trans_le P.gj)
  have kp := P.pos_far (P.bx.trans P.xb)
  have ep : 0 < f P.η :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr P.eb.ne'))
      (abs_pos.mpr (sub_ne_zero.mpr (P.ar.trans P.re).ne))
  have np := P.pos_far (P.bg.trans P.gn)
  have fp := P.pos_far P.bf
  have dp := P.pos_far ((P.bg.trans_le P.gj).trans_le P.jd)
  have xx := P.Xp
  have kk := P.Kp
  have aa := P.Ap
  have h₇ : f P.c * f P.d * f P.j * (f P.η * f P.β * f P.N) <
      f P.f * P.X * f P.δ * (f P.ρ * P.K * P.anchor) := by
    have dq := P.pos_far (P.bs.trans P.sd)
    have aux := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₄ cp) jp
    apply (mul_lt_mul_of_pos_right aux (mul_pos (mul_pos ep kp) np)).trans_le
    dsimp only [f] at *
    gcongr
  have hw := mul_lt_mul_of_pos_left h₇ aa
  have hh : P.B*P.toLayout.S*P.H*P.L*(f P.ρ*f P.f*P.G*f P.δ) =
      P.A*(f P.c*f P.d*f P.j*(f P.η*f P.β*f P.N)) := by
    rw [P.A_eq]
    exact P.paired
  apply lt_of_mul_lt_mul_left _
    (mul_pos aa (mul_pos (mul_pos hp fp) dp)).le
  apply lt_of_eq_of_lt _ ((hh.trans_lt hw).trans_eq (by
    change P.A * (f P.f*P.X*f P.δ*(f P.ρ*P.K*P.anchor)) =
      P.A*(f P.ρ*f P.f*f P.δ)*(P.X*P.K*P.anchor)
    ring))
  rw [← P.Aq_eq]
  ring

theorem qG : P.q * P.G < P.K := by
  apply lt_of_mul_lt_mul_right _ (mul_pos P.Hp P.Lp).le
  have hk := P.Kp
  have hl := P.Lp
  have hh := P.Hp
  have hp : 0 < P.anchor := (P.pos_far (P.bg.trans P.gn)).trans_le P.anchorN
  calc
    _ = P.q*P.H*P.L*P.G := by ring
    _ < _ := P.paired_bound
    _ ≤ P.H*P.K*P.L := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right P.XH.le hk.le) P.anchorL hp.le (mul_pos hh hk).le
    _ = _ := by ring

theorem q1 : P.q < 1 := by
  exact (mul_lt_mul_iff_left₀ P.Gp).mp (by simpa only [one_mul] using P.qG.trans P.KG)

end Physical

end
end SPR.N8.Back
