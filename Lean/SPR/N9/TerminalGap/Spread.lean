import SPR.N9.TerminalGap.Long

/-!
# A long preceding interval forces a larger terminal radius
-/
namespace SPR.N9.TerminalGap.Roots
noncomputable section

variable (R : Roots) {p q P Q A B U V k : ℝ}

/-- The long-gap alternative does not need a bound on the ratio of
the terminal distances. -/
theorem spread (hj : R.j < p) (hpq : p < q) (h : R.Station p A U) (g : R.Station q B V)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : V - U ≤ 3 * (q - p) / (p * q))
    (hp : 0 < P) (hq : 0 < Q) (hk : 0 < k)
    (hc : Q * (p - R.s) < P * (q - R.s))
    (he : Q = P + (q - p) * (P * A + (q - p) * k))
    (hf : P = Q - (q - p) * (Q * B - (q - p) * k))
    (ht : 20 * (R.j - R.m) ≤ R.j - R.s) :
    9 * (R.j - R.m) ^ 2 < 4 * ((p - R.j) * (q - R.j)) := by
  have hm := sub_pos.mpr R.mj
  have hx := sub_pos.mpr hj
  have hy := sub_pos.mpr (hj.trans hpq)
  have hb := long_bound (A := A) (B := B) hx (sub_lt_sub_right hpq R.j)
    hm ht hp hq hk
  have hs := remote hx hy hm ht
  simp only [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hb hs
  have drop := hb hc he hf (R.floor hj hu h) (R.floor (hj.trans hpq) hv g)
  have h₁ : charge p q R.j < 2*charge p q R.m + 41*(1/(400*(R.j-R.m)^2)) := by
    change charge p q R.s ≤ _ at hs
    have hd := sub_pos.mpr hpq
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [drop,R.difference hj hpq h g hw,mul_le_mul_of_nonneg_left hs hd.le]
  by_contra! h₀
  have h₂ := compare_charge hj (hj.trans hpq) R.mj (by norm_num : (0:ℝ) < 2/3)
    (by linarith only [h₀])
  have h₃ : 1600*(1/(400*(R.j-R.m)^2)) ≤ 9*charge p q R.j := by
    unfold charge
    rw [mul_one_div,mul_one_div,div_le_div_iff₀ (by positivity) (mul_pos hx hy)]
    linarith only [h₀]
  linarith only [h₁,h₂,h₃,show 0 < charge p q R.j from one_div_pos.mpr (mul_pos hx hy)]

end
end SPR.N9.TerminalGap.Roots
