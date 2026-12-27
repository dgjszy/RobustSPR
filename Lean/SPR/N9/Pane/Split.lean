import SPR.N9.Pane.Directed

/-!
# Two-sided arithmetic for a signed numerator
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic

theorem denom_pos {a b : ℕ} (ha : a < unit) (hb : b ≤ unit) :
    0 < 2*unit-high a b := by
  have he : a*b/unit ≤ a := calc
    _ ≤ a*unit/unit := Nat.div_le_div_right (Nat.mul_le_mul_left a hb)
    _ = a := Nat.mul_div_cancel a (by decide : 0 < unit)
  unfold high
  omega

theorem credit {a l u : ℕ} {q x : ℝ} (hl : Lo l q) (hu : Hi u q) (hp : 0 < q)
    (hb : 0 < l) (hx : 0 ≤ x) (he : val a ≤ 1+q*(1-x)) :
    Hi (unit+quoHi (unit-a) l-quot (a-unit) u) x := by
  have h₁ := Hi.one.add ((hiPart Hi.one (Lo.self a)).div hl hb)
  have h₂ := (loPart (Lo.self a) Hi.one).div hu hp
  have hh : x ≤ 1+max 0 (1-val a)/q-max 0 (val a-1)/q := by
    rcases le_total (val a) 1 with h | h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
      field_simp
      linarith only [he]
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
      field_simp
      linarith only [he]
  exact (h₁.sub h₂ (sub_nonneg.mp (hx.trans hh))).to hx hh

end
end SPR.N9.Pane
