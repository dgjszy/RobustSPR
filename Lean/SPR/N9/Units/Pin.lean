import SPR.N9.Units.Positive

/-!
# All marked positive rows are carried by one change of units
-/

namespace SPR.N9.Units

noncomputable section

open Polynomial Bands Ratio Normal

namespace Change

variable {D : Data} {i : ℕ} {s : Bool} (M : Change)

/-- Preserve the actual root comparisons and the selected corner. -/
def pin (p : Pin D i s) : Pin (M.move D) i s where
  t := p.t / M.h
  pos := div_pos p.pos M.hp
  left j a b := div_lt_div_of_pos_right (p.left j a b) M.hp
  right j a b := div_lt_div_of_pos_right (p.right j a b) M.hp
  before e u k a b := div_lt_div_of_pos_right (p.before e u k a b) M.hp
  after e u k a b := div_lt_div_of_pos_right (p.after e u k a b) M.hp
  sign e := by
    rw [move,M.read,mul_div_cancel₀ _ M.hp.ne']
    exact (p.sign e).left (M.sp e)
  zero u v hu hv := by
    rw [M.sheet,M.read,mul_div_cancel₀ _ M.hp.ne',p.zero u v hu hv,mul_zero]

/-- Make both weak axes and the lower true odd axis monic. -/
theorem choose (V : D.Valid) {x : ℝ} (hx : 0 < x) :
    ∃ M : Change, M.h = x ∧ (∀ e, ((M.move D).P e).coeff 4 = 1) ∧
      ((M.move D).A true false).coeff 4 = 1 := by
  let s (e : Bool) := ((D.P e).coeff 4 * x ^ 4)⁻¹
  let r := ((D.A true false).coeff 4 * x ^ 4)⁻¹
  have hs (e : Bool) : 0 < s e := inv_pos.mpr (mul_pos (V.lead _) (pow_pos hx _))
  have hr : 0 < r := inv_pos.mpr (mul_pos (V.top _ _) (pow_pos hx _))
  let M : Change := ⟨x, hx, s, fun e ↦ if e then r else s true * r / (s false * x), hs,
    (fun (e : Bool) ↦ by
      cases e
      · exact div_pos (mul_pos (hs _) hr) (mul_pos (hs _) hx)
      · exact hr), by
      change s false * (s true * r / (s false * x)) * x = s true * r
      have := hs false
      field_simp⟩
  refine ⟨M,rfl,fun e ↦ ?_,?_⟩
  · rw [move,M.coeff]
    exact inv_mul_cancel₀ (mul_pos (V.lead e) (pow_pos hx 4)).ne'
  · rw [move,M.coeff]
    exact inv_mul_cancel₀ (mul_pos (V.top true false) (pow_pos hx 4)).ne'

end Change

end
end SPR.N9.Units

