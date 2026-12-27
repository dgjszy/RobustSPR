import SPR.N8.Horizontal.Transform

/-!
# A positive affine factor at the two poles
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal

/-- One remaining degree at a saturated sheet. -/
structure Line where
  k : ℝ
  a : ℝ
  kp : 0 < k
  ap : 0 < a

namespace Line

variable (L : Line)

def val (t : ℝ) := L.k*t + L.a
def ratio (c d : ℝ) := L.val c / L.val d

theorem pos {t : ℝ} (ht : 0 < t) : 0 < L.val t := add_pos (mul_pos L.kp ht) L.ap

theorem positive {c d : ℝ} (h : 0 < c) (e : c < d) : 0 < L.ratio c d :=
  div_pos (L.pos h) (L.pos (h.trans e))

theorem top {c d : ℝ} (h : 0 < c) (e : c < d) : L.ratio c d < 1 :=
  (div_lt_one (L.pos (h.trans e))).mpr (add_lt_add_left (mul_lt_mul_of_pos_left e L.kp) _)

theorem bottom {c d : ℝ} (h : 0 < c) (e : c < d) : c/d < L.ratio c d := by
  have hd := h.trans e
  rw [ratio,div_lt_div_iff₀ hd (L.pos hd),val,val]
  linarith only [mul_pos (sub_pos.mpr e) L.ap]

theorem form {c d s y z : ℝ} (hd : 0 < d) (he : y + s * z ≠ 0) :
    (y+s*z) * L.val (node c d s y z) = L.val d * (y+s*L.ratio c d*z) := by
  have := L.pos hd
  unfold ratio
  rw [show L.val (node c d s y z) = L.k*node c d s y z+L.a from rfl,node]
  field_simp
  unfold val
  ring

end Line
end
end SPR.N9.Roof

