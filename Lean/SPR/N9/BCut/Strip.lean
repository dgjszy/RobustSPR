import Mathlib.Tactic

/-!
# Sixteen readings of the same contact balance
-/
namespace SPR.N9.BCut
noncomputable section

variable {r s h l R p g u a b c d j z E B L o J q : ℝ}

/-- We compare h with j and γ with o, leaving the three actual denominator factors.
The sign changes at ρ and η have already been extracted as positive numbers. -/
theorem strip (eq : (r * s * h * l) * (R * p * g * u) * a = b * (c * d * j * z) * (E * B * L * o))
    (hr : 0 < r * a) (hs : 0 < s) (hh : 0 < h) (hl : 0 < l)
    (hR : 0 < R) (hp : 0 < p) (hg : 0 < g) (hu : 0 < u)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) (he : 0 < E)
    (hB : 0 < B) (hv : r * a < J * (b * z)) (hj : h < j) (ho : g < o)
    (hlq : l < q) (huq : u < q) (hL : g < L) :
    c * E * d * B * g < J * s * p * R * q ^ 2 := by
  have hj' := hh.trans hj
  have ho' := hg.trans ho
  have hr' := mul_pos (mul_pos hb hz) (mul_pos hj' ho')
  have h₁ := mul_lt_mul_of_pos_left hL (mul_pos (mul_pos (mul_pos hc he) hd) hB)
  have h₂ := mul_lt_mul hv (mul_lt_mul hj ho.le hg hj'.le).le (mul_pos hh hg) (hr.trans hv).le
  have h₃ := mul_lt_mul h₂ (mul_lt_mul hlq huq.le hu (hl.trans hlq).le).le
    (mul_pos hl hu) ((mul_pos hr (mul_pos hh hg)).trans h₂).le
  refine h₁.trans (lt_of_mul_lt_mul_right ?_ hr'.le)
  linarith only [eq,mul_lt_mul_of_pos_right h₃ (mul_pos (mul_pos hs hp) hR)]

end
end SPR.N9.BCut
