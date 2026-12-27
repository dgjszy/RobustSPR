import SPR.N9.Room115.Advance
import SPR.N9.Width115.Both
import SPR.N9.Terminal.Order

/-!
# The same odd width controls both the leading amplitude and the first three roots

All width hypotheses are used in the physical chart before translation.
-/
namespace SPR.N9.Width115.Axis
noncomputable section
variable (A : Axis)

/-- Deleting the last root reverses the ordering of the two monic cubics. -/
theorem cubic_order {t : ℝ} (ht : A.π < t) :
    (t - A.ρ) * (t - A.π) * (t - A.γ) < (t - A.α) * (t - A.i) * (t - A.k) := by
  have hp : 0 < A.opening := by unfold opening; linarith only [A.room]
  have ha := mul_pos hp (mul_pos (sub_pos.mpr (A.rp.trans ht)) (sub_pos.mpr ht))
  have hb := mul_pos (sub_pos.mpr A.uniform)
    (sub_pos.mpr (A.ar.trans (A.rp.trans ht)))
  have hc := mul_pos A.prod_pos (add_pos (sub_pos.mpr (A.ai.trans A.ik)) A.gap_pos)
  simp only [prod, opening, gap] at ha hb hc
  linarith only [ha, hb, hc]

theorem mass_order : A.g * (A.δ - A.α) < A.p * (A.n - A.α) := by
  have hp : 0 < A.opening := by unfold opening; linarith only [A.room]
  exact (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hp) A.gp).trans_le (A.late A.ap.le)

end
end SPR.N9.Width115.Axis

namespace SPR.N9.Terminal.Frame
noncomputable section
variable (C : Frame)

theorem odd_mass : C.lead false true * C.n < C.lead false false * C.N :=
  (C.ok.physical false).mass_order

theorem odd_cubics :
    (C.y - C.ω) * (C.y - C.η) * (C.y - C.k) < C.y * (C.y - C.ξ) * (C.y - C.K) := by
  have he : C.η < C.k := sub_lt_sub_right (C.ok.upper false true (by decide : (1 : Fin 4) < 2)) _
  have hh := he.trans (C.kh.trans (C.hn.trans C.ny))
  have hj : C.D.z false true 1 < C.six.t := by
    unfold η y at hh
    linarith only [hh]
  have hp := (C.ok.physical false).cubic_order (t := C.six.t) hj
  simp only [y, ω, η, k, ξ, K, sub_sub_sub_cancel_right]
  exact hp

end
end SPR.N9.Terminal.Frame
