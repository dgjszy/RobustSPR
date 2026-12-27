import SPR.N9.Pencil.Layout

/-!
# All four rows in the original high-frequency coordinate
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}


/-- The fifth and the four subsequent physical positions. Only the latter
four have the reciprocal coordinate below one. -/
structure Node (M : Limit.Model ptn) where
  T : ℝ
  weak : M.D.w 5 < T

namespace Node
variable (n : Node M)

abbrev x := k M / n.T
def B (v : ℝ) := 1 - v/n.T

theorem hi : (H M).i < n.T :=
  lt_trans ((M.xBetween false 2).2 1 (by decide)) n.weak

theorem tp : 0 < n.T := (H M).ip.trans n.hi
theorem xp : 0 < n.x := div_pos (H M).kp n.tp

theorem low (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 5) : M.D.w j < n.T := by
  rcases hu.eq_or_lt with rfl|h
  · exact n.weak
  exact (M.wm _ _ hj h (by decide)).trans n.weak

theorem gamma : (E M).γ < k M := (tracks M).last

theorem Bpos {v : ℝ} (hv : v < n.T) : 0 < n.B v :=
  sub_pos.mpr ((div_lt_one n.tp).mpr hv)

theorem Bw (i : ℕ) (h : 1 ≤ i) (h' : i ≤ 5) : 0 < n.B (M.D.w i) :=
  n.Bpos (n.low i h h')

theorem Bγ : 1 - n.x < n.B (E M).γ :=
  sub_lt_sub_left (div_lt_div_of_pos_right (gamma (M := M)) n.tp) _

theorem shift (u : ℝ) (hu : 0 < u) :
    n.B u = (k M/u - n.x)/(k M/u) := by
  have hk := (H M).kp
  unfold B x
  field_simp

theorem shift' (u : ℝ) (hu : 0 < u) :
    n.B u = u / k M * (k M/u - n.x) := by
  have hk := (H M).kp
  unfold B x
  field_simp

def pe := (M.D.P false).coeff 4 / (frame M).c *
    (n.B (M.D.w 1) * n.B (M.D.w 3) * n.B (M.D.w 5))
def po := (M.D.P true).coeff 4 / ((frame M).r * (frame M).s) *
    (n.B (M.D.w 2) * n.B (M.D.w 4))
def he := (E M).μ * ((E M).δ / k M) * (n.B (E M).ρ * n.B (E M).π)
def ho := (H M).n / k M * (n.B (H M).α * n.B (H M).i)

def Q := n.pe * n.he / (k M * n.po * n.ho)

theorem pe_pos : 0 < n.pe :=
  mul_pos (div_pos (M.lead false) ((frame M).bp.trans (frame M).bc))
    (mul_pos (mul_pos (n.Bw 1 (by decide) (by decide)) (n.Bw 3 (by decide) (by decide)))
      (n.Bw 5 (by decide) (by decide)))

theorem po_pos : 0 < n.po :=
  mul_pos (div_pos (M.lead true) (mul_pos ((frame M).ap.trans (frame M).ar)
    ((frame M).up.trans (frame M).us)))
    (mul_pos (n.Bw 2 (by decide) (by decide)) (n.Bw 4 (by decide) (by decide)))

theorem he_pos : 0 < n.he := by
  have h : (E M).π < n.T :=
    lt_trans (M.bands false true true false 1 1 (by decide)) n.hi
  exact mul_pos (mul_pos (E M).μp (div_pos (E M).dp (H M).kp))
    (mul_pos (n.Bpos ((E M).rs.trans h)) (n.Bpos h))

theorem ho_pos : 0 < n.ho := by
  have h := n.hi
  exact mul_pos (div_pos (H M).np (H M).kp)
    (mul_pos (n.Bpos ((H M).ar.trans ((H M).rs.trans ((H M).si.trans h)))) (n.Bpos h))

theorem qp : 0 < n.Q := div_pos (mul_pos n.pe_pos n.he_pos)
  (mul_pos (mul_pos (H M).kp n.po_pos) n.ho_pos)

end Node
end
end SPR.N9.Pencil

