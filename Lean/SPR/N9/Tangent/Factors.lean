import SPR.N9.Tangent.Reading

/-!
# Normalized displacements of three roots beyond the second reading

The logarithmic two-point comparison converts to a strict product bound.
The first derivative uses the same displacement as the second reading.
-/

namespace SPR.N9.Tangent

open Polynomial SPR.General.RadiusBound Ratio

noncomputable section

/-- Interval length divided by the distance to the pole. -/
def gap (x y z : ℝ) := (y - x) / (z - x)

variable {x y a b c d : ℝ} {p : ℝ[X]}

theorem gap_pos (h : x < y) (ha : y < a) : 0 < gap x y a :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans ha))

theorem gap_small (h : x < y) (ha : y < a) : gap x y a < 1 := by
  rw [gap,div_lt_one (sub_pos.mpr (h.trans ha))]
  exact sub_lt_sub_right ha x

theorem gap_anti (h : x < y) (ha : y < a) (hab : a < b) : gap x y b < gap x y a :=
  div_lt_div_of_pos_left (sub_pos.mpr h) (sub_pos.mpr (h.trans ha))
    (sub_lt_sub_right hab x)

private theorem log_gap (h : x < y) (ha : y < a) :
    Real.log (1 - gap x y a) = step x y a := by
  have h₁ := sub_ne_zero.mpr (h.trans ha).ne'
  have h₂ := sub_ne_zero.mpr ha.ne'
  have he : 1 - gap x y a = (a - y) / (a - x) := by
    rw [gap]
    field_simp
    ring
  rw [he,Real.log_div h₂ h₁,step,changeLog,← neg_sub y a,← neg_sub x a,
    Real.log_neg_eq_log,Real.log_neg_eq_log]

theorem gap_product (h : x < y) (ha : y < a) (hb : y < b) (hc : y < c) (hd : y < d)
    (hg : step x y a + step x y b < step x y c + step x y d) :
    (1 - gap x y a) * (1 - gap x y b) < (1 - gap x y c) * (1 - gap x y d) := by
  have h₁ := sub_pos.mpr (gap_small h ha)
  have h₂ := sub_pos.mpr (gap_small h hb)
  have h₃ := sub_pos.mpr (gap_small h hc)
  have h₄ := sub_pos.mpr (gap_small h hd)
  rw [← Real.log_lt_log_iff (mul_pos h₁ h₂) (mul_pos h₃ h₄),
    Real.log_mul h₁.ne' h₂.ne',Real.log_mul h₃.ne' h₄.ne',
    log_gap h ha,log_gap h hb,log_gap h hc,log_gap h hd]
  exact hg

theorem triple (ha : x < a) (hb : x < b) (hc : x < c) (y : ℝ) :
    Reading x y (nodeProduct ![a,b,c])
      ((1 - gap x y a) * (1 - gap x y b) * (1 - gap x y c))
      (-(gap x y a + gap x y b + gap x y c)) := by
  have z := ((Reading.linear (y := y) ha.ne).mul (Reading.linear hb.ne)).mul
    (Reading.linear hc.ne)
  rw [nodeProduct,Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  convert! z using 1
  unfold gap
  ring

theorem cubic (ha : x < a) (hab : a < b) (hbc : b < c) (y : ℝ)
    (hd : p.natDegree ≤ 3) (hp : p.eval x ≠ 0)
    (za : p.eval a = 0) (zb : p.eval b = 0) (zc : p.eval c = 0) :
    Reading x y p ((1 - gap x y a) * (1 - gap x y b) * (1 - gap x y c))
      (-(gap x y a + gap x y b + gap x y c)) := by
  have hr : StrictMono ![a,b,c] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    exact hbc
  have hz : ∀ i : Fin 3, p.eval (![a,b,c] i) = 0 := by
    intro i
    fin_cases i
    · exact za
    · exact zb
    exact zc
  obtain ⟨q,hq⟩ := nodeProduct_dvd hr.injective hz
  rw [hq,eval_mul] at hp
  have ht := (triple ha (ha.trans hab) (ha.trans (hab.trans hbc)) y).mul
    (Reading.constant (right_ne_zero_of_mul hp) (quotient_degree hd hq))
  rwa [mul_one,add_zero,← hq] at ht

end
end SPR.N9.Tangent
