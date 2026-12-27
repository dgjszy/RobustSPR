import SPR.N9.PolePair.Atom

/-!
# Decoupling a constant and a positive analytic tail
-/

namespace SPR.N9.PolePair

noncomputable section


namespace Atom

variable {u v k h t r s : ℝ}
variable (S : Atom u k h)

def pay (s : ℝ) := S.m * (S.p - s) - S.b
def help (s t : ℝ) := S.pay s / (S.p - t) + S.b * (S.q - s) / ((S.p - t) * (S.q - t))

theorem pay_gt (hs : s < u) : 0 < S.m * (u - s) ∧ S.m * (u - s) < S.pay s := by
  refine ⟨mul_pos S.mp (sub_pos.mpr hs),?_⟩
  rw [pay]
  linarith only [S.gap]

theorem diff (hh : k < h) (ht : t < k) : DifferentiableAt ℝ S.f t := by
  have hp := sub_ne_zero.mpr (ht.trans_le S.kp).ne'
  have hq := sub_ne_zero.mpr ((ht.trans hh).trans_le S.hq).ne'
  have h₀ := mul_ne_zero hp hq
  unfold f
  fun_prop (disch := assumption)

theorem help_eq (hh : k < h) (ht : t < k) (s : ℝ) :
    S.help s t = S.m + (t - s) * S.f t := by
  have hp := sub_pos.mpr (ht.trans_le S.kp)
  have hq := sub_pos.mpr ((ht.trans hh).trans_le S.hq)
  rw [help,pay,f]
  field_simp
  ring

theorem assist_pos (hs : s < u) (hu : u < k) (hh : k < h) (ht : t < k) :
    0 < S.help s t := by
  have hp := sub_pos.mpr (ht.trans_le S.kp)
  have hq := sub_pos.mpr ((ht.trans hh).trans_le S.hq)
  have he := S.pay_gt hs
  exact add_pos (div_pos (he.1.trans he.2) hp)
    (div_pos (mul_pos S.bp (sub_pos.mpr (((hs.trans hu).trans hh).trans_le S.hq))) (mul_pos hp hq))

end Atom

end
end SPR.N9.PolePair

