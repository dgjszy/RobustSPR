import SPR.N8.Central.Secants

/-!
# The two residues on the right

A positive difference between their contributions persists on moving
all three left arguments to the right. The same formula also compares
the two possible base points zero and r.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

variable {p : ℝ[X]} {z r N n a b x y : ℝ}

def weight (N n t : ℝ) := (N-t)/(n-t)

theorem weight_pos (ht : a < N) (hn : N < n) : 0 < weight N n a :=
  div_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans hn))

theorem weight_le (ha : a ≤ b) (hb : b < N) (hn : N < n) :
    weight N n b ≤ weight N n a := by
  rw [weight,weight,div_le_div_iff₀ (sub_pos.mpr (hb.trans hn))
    (sub_pos.mpr (ha.trans_lt (hb.trans hn)))]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hn.le)]

def radius (z N n a b : ℝ) := (N-z)*(n-N)*(N-a)*(N-b)

theorem radius_pos (hz : z < N) (ha : a < N) (hb : b < N) (hn : N < n) :
    0 < radius z N n a b :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hn))
    (sub_pos.mpr ha)) (sub_pos.mpr hb)

theorem bias_eq (hz : z < N) (ha : a < N) (hb : b < N) (hn : N < n) :
    bias p z N n a b * radius z N n a b =
      J p N - J p n * (weight N n z * weight N n a * weight N n b) := by
  have h₁ := sub_pos.mpr hz
  have h₂ := sub_pos.mpr ha
  have h₃ := sub_pos.mpr hb
  have h₄ := sub_pos.mpr hn
  have h₅ := sub_pos.mpr (hz.trans hn)
  have h₆ := sub_pos.mpr (ha.trans hn)
  have h₇ := sub_pos.mpr (hb.trans hn)
  unfold bias Z B₀ V weight radius
  field_simp

/-- Only the sign of J(n) is used to transport a positive contribution. -/
theorem bias_le (hj : 0 ≤ J p n) (hz : z ≤ r) (ha : a ≤ x) (hb : b ≤ y)
    (hr : r < N) (hx : x < N) (hy : y < N) (hn : N < n)
    (h : 0 < bias p z N n a b) : bias p z N n a b ≤ bias p r N n x y := by
  have h₁ := weight_pos hr hn
  have h₂ := weight_pos hx hn
  have h₃ := weight_pos hy hn
  have h₄ := weight_le hz hr hn
  have h₅ := weight_le ha hx hn
  have h₆ := weight_le hb hy hn
  have h₇ := sub_pos.mpr hn
  have h₈ := sub_pos.mpr hr
  have h₉ := sub_pos.mpr hx
  have h₀ := sub_pos.mpr hy
  have hp := sub_pos.mpr (hz.trans_lt hr)
  have hq := sub_pos.mpr (ha.trans_lt hx)
  have hm : radius r N n x y ≤ radius z N n a b := by
    unfold radius
    gcongr
  apply le_of_mul_le_mul_right _ (radius_pos hr hx hy hn)
  refine (mul_le_mul_of_nonneg_left hm h.le).trans ?_
  rw [bias_eq (hz.trans_lt hr) (ha.trans_lt hx) (hb.trans_lt hy) hn,bias_eq hr hx hy hn]
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul h₄ h₅ h₂.le (h₁.le.trans h₄)) h₆ h₃.le
    (mul_pos (h₁.trans_le h₄) (h₂.trans_le h₅)).le) hj

end
end SPR.N8.Central
