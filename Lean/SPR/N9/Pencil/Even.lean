import SPR.N9.Pencil.Products
import SPR.N9.Pencil.Width

/-!
# Use the same upper even product including its first three factors
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Node
variable (n : Node M)

theorem lower_width (hz : (E M).n < n.T) :
    n.val (M.D.W false) ≤ (E M).μ *
      (n.B (E M).ρ*n.B (E M).π*n.B (E M).γ*(1-(E M).δ/(E M).n)) := by
  apply le_trans (width_decreasing (E M).W (E M).deg (E M).nn (E M).np hz.le)
  have he (t a b c d : ℝ) (ht : 0 < t) :
      (E M).μ * ((t-a)*(t-b)*(t-c)*(t-d)) / t^4 =
        (E M).μ * ((1-a/t)*(1-b/t)*(1-c/t)*(1-d/t)) := by field_simp
  rw [(E M).prod,sub_self,mul_zero,mul_zero,sub_zero,he _ _ _ _ _ (E M).np]
  exact last_bound (E M).μp ((E M).a0.trans (E M).ar.le) (E M).rs
    ((E M).si.trans ((E M).ik.trans (E M).kg)) (E M).gd (E M).dn hz.le

theorem lower (hz : (E M).n < n.T) :
    ((frame M).η - n.x) * n.B (E M).γ ≤ n.fee false := by
  have hs : n.val (M.D.W false) =
      n.val (M.D.A false true) - n.val (M.D.A false false) := by
    rw [val,Normal.Data.W,eval_sub,sub_div]
    rfl
  have h := n.lower_width hz
  rw [hs] at h
  rw [fee,le_div_iff₀ n.he_pos]
  have he := (div_eq_iff n.he_pos.ne').mp n.upper
  rw [he] at h
  apply le_trans _ (sub_le_comm.mp h)
  apply le_of_eq
  have hδ : (E M).δ / k M * ((frame M).ξ - (frame M).η) =
      1 - (E M).δ / (E M).n := by
    change (E M).δ / k M * (k M / (E M).δ - k M / (E M).n) = _
    field_simp [(E M).dp.ne',(H M).kp.ne',(E M).np.ne']
  rw [← hδ,Node.he]
  ring

end Node
end
end SPR.N9.Pencil

