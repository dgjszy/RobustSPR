import SPR.N9.Ratio115.Position

/-!
# Cancel the late location by one square
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

theorem twice {s a b r : ℝ} (ha : 0 < a) (hh : 0 < s) (hp : 0 < s*b*r) :
    r + 2*Real.sqrt (s*b*r) ≤ s*a + r*(1+b/a) := by
  rw [← le_sub_iff_add_le',show s*a+r*(1+b/a)-r = (s*a^2+r*b)/a by field_simp; ring,
    le_div_iff₀ ha]
  have hs := sq_nonneg (s*a-Real.sqrt (s*b*r))
  rw [sub_sq,Real.sq_sqrt hp.le] at hs
  apply le_of_mul_le_mul_left _ hh
  linarith only [hs]

def test (q : ℝ) := lastRate (D := D) q +
  2*Real.sqrt (F.size*F.separation*lastRate (D := D) q)

theorem scalar {p q : ℝ} (h : D.Live) (b : F.Budget) (hn : D.ν < D.m)
    (hj : D.j < p) (hq : p < q)
    (hs : D.L.val D.τ/(p-D.τ)/(q-D.τ) < D.L.val D.x/(p-D.x)/(q-D.x)) :
    D.window*F.test q < 1 := by
  have hm := twice F.height_pos F.size_pos (mul_pos (mul_pos F.size_pos F.sep_pos)
    (rate_pos (qb hj hq)))
  have ha := hm.trans_lt (add_lt_add F.first_lower (F.last_lower (qb hj hq)))
  exact (mul_lt_mul_of_pos_left ha D.window_pos).trans (F.free_window h b hn hj hq hs)

end
end SPR.N9.Twelve.Frame.Fifth
