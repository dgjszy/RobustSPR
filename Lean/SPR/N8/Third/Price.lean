import SPR.N8.Third.Tangent
import SPR.N8.Third.Product

/-!
# The first-order price contradiction for a one-ended witness

Both evaluations and the derivative come from the same actual width.
The price argument only uses weak nonnegativity of the spectra after
division by the origin, allowing an extra zero there.
-/

namespace SPR.N8.Third

open Polynomial Middle

noncomputable section

variable {Y F E H : ℝ[X]} {a b u v p q r w m d z : ℝ}

private theorem gap_scale (hab : a < b) (hbu : b < u) :
    u-b = (u-a)*(1-fraction a b u) := by
  rw [complement hab hbu,mul_div_cancel₀ _ (sub_pos.mpr (hab.trans hbu)).ne']

private theorem full_ratio (h : Order a b u v p q r w) (hm : 0 < m * a + d) :
    full m d w u v b = full m d w u v a * ((1+(b-a)*(m/(m*a+d))) *
      ((1-fraction a b u)*(1-fraction a b v))^2*(1-fraction a b w)^2) := by
  have hh : m*b+d = (m*a+d)*(1+(b-a)*(m/(m*a+d))) := by
    field_simp
    ring
  unfold full
  rw [hh,gap_scale h.ab h.bu,gap_scale h.ab (h.bu.trans h.uv),
    gap_scale h.ab (h.bq.trans (h.qr.trans h.rw))]
  ring

private theorem triple_ratio (h : Order a b u v p q r w) :
    triple p q r b = triple p q r a *
      ((1-fraction a b p)*(1-fraction a b q)*(1-fraction a b r)) := by
  unfold triple
  rw [gap_scale h.ab h.bp,gap_scale h.ab h.bq,gap_scale h.ab (h.bq.trans h.qr)]
  ring

/-- Five specified positive cuts of the two diminished spectra suffice. -/
theorem Readings.impossible (f : Readings Y F E H a b u v p q r w m d)
    (h : Order a b u v p q r w) (he : Width E)
    (hq : q ≤ z) (hr : z ≤ r) (hz : Y.eval z = 0)
    (sa : F.eval a + E.eval a < 0) (sb : 0 < F.eval b + E.eval b)
    (su : F.eval u < 0) (sv : 0 < F.eval v) : False := by
  have hd := f.distance h hq hr hz sa sb su sv
  have hw := h.bq.trans (h.qr.trans h.rw)
  have hb := h.start.trans h.ab
  have hp := he.pos _ h.start
  have hh := product (fraction_pos h.ab h.bu) (fraction_lt h.ab h.bu)
    (fraction_pos h.ab (h.bu.trans h.uv)) (fraction_anti h.ab h.bu h.uv)
    (fraction_pos h.ab hw) (fraction_lt h.ab hw) (fraction_pos h.ab h.bp)
    (fraction_anti h.ab (h.bu.trans h.uv) h.vq) (fraction_pos h.ab (h.bq.trans h.qr))
    hd (mul_nonneg (sub_nonneg.mpr h.ab.le) (he.slope_nonneg h.start)) (f.tangent h he)
  have he₁ := f.equal (Or.inl (rfl : a = a))
  have he₂ := f.equal (Or.inr (rfl : b = b))
  have hk : 0 < triple p q r b :=
    mul_pos (mul_pos (sub_pos.mpr h.bp) (sub_pos.mpr h.bq)) (sub_pos.mpr (h.bq.trans h.qr))
  have h₁ : 0 < triple p q r a := mul_pos
    (mul_pos (sub_pos.mpr (h.ab.trans h.bp)) (sub_pos.mpr (h.ab.trans h.bq)))
    (sub_pos.mpr (h.ab.trans (h.bq.trans h.qr)))
  have hm := add_pos_of_pos_of_nonneg (mul_pos f.leading h.start) f.constant
  have h₂ : E.eval a * (1+(b-a)*slope E a) ≤ E.eval b := by
    unfold Middle.slope
    rw [mul_add,mul_one,mul_left_comm,mul_div_cancel₀ _ hp.ne']
    exact width_tangent he h.start hb
  have h₃ := mul_le_mul_of_nonneg_left h₂ hk.le
  rw [full_ratio h hm,he₁] at he₂
  rw [triple_ratio h] at h₃ he₂
  linarith only [he₂,h₃,mul_lt_mul_of_pos_left hh (mul_pos h₁ hp)]

end
end SPR.N8.Third
