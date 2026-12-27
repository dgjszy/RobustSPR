import SPR.N9.Fall.Move

/-!
# The same cubic evaluated in the other argument
-/

namespace SPR.N9.Fall

noncomputable section

namespace Cubic

variable (A : Cubic)


def J (k h t : ℝ) := (h-t)*(k-t)/(A.d-t)
def R (k h t : ℝ) := t*(t-A.c)/((t-A.e)*A.J k h t)

theorem jp {k h t : ℝ} (hk : A.d < k) (hh : k < h) (ht : t < A.d) : 0 < A.J k h t :=
  div_pos (mul_pos (sub_pos.mpr ((ht.trans hk).trans hh)) (sub_pos.mpr (ht.trans hk)))
    (sub_pos.mpr ht)

theorem rp {k h t : ℝ} (hk : A.d < k) (hh : k < h) (h₀ : A.c < t) (ht : t < A.d) :
    0 < A.R k h t :=
  div_pos (mul_pos (A.ep.trans (A.ec.trans h₀)) (sub_pos.mpr h₀))
    (mul_pos (sub_pos.mpr (A.ec.trans h₀)) (A.jp hk hh ht))

theorem bridge {k h : ℝ} (hk : A.d < k) (hh : k < h) (hl : A.value h < A.value k) :
    A.R k h A.v - A.R k h A.u <
      (A.v-A.u)*(A.e*(A.c-A.e)/((A.v-A.e)*(A.u-A.e)*A.J k h A.e)) := by
  have hv := A.vd.trans hk
  have hp := ((A.falls_iff hv hh).mp hl)
  let w := (A.v-A.u)/((k-A.v)*(h-A.v))
  have hw : 0 < w := div_pos (sub_pos.mpr A.uv)
    (mul_pos (sub_pos.mpr hv) (sub_pos.mpr (hv.trans hh)))
  have h₀ := sub_pos.mpr A.uv
  have h₁ := sub_pos.mpr hv
  have h₂ := sub_pos.mpr (hv.trans hh)
  have h₃ := sub_pos.mpr (A.ev.trans hv)
  have h₄ := sub_pos.mpr (A.uv.trans hv)
  have h₅ := sub_pos.mpr (A.ev.trans (hv.trans hh))
  have h₆ := sub_pos.mpr (A.uv.trans (hv.trans hh))
  have h₇ := sub_pos.mpr A.ev
  have h₈ := sub_pos.mpr A.eu
  have hf : w * (A.front * (A.portion A.e k * A.portion A.e h)) =
      (A.v-A.u)*(A.e*(A.c-A.e)/((A.v-A.e)*(A.u-A.e)*A.J k h A.e)) := by
    unfold w front P portion J
    field_simp
    ring
  have hm : w * (A.mid * (A.portion A.u k * A.portion A.u h)) = A.R k h A.u := by
    unfold w mid P portion R J
    field_simp
    ring
  have hb : w * A.back = A.R k h A.v := by
    unfold w back P R J
    field_simp
    ring
  rw [sub_lt_iff_lt_add,← hb,← hm,← hf,← mul_add]
  exact mul_lt_mul_of_pos_left hp hw

end Cubic

end
end SPR.N9.Fall

