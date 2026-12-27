import SPR.N9.Budget115.Signed

/-!
# All twelve costs share one secant
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 Budget115
variable (D : Frame)

def total (p : ℝ) := D.nearSum + D.farSum p + D.additional

namespace Live
variable {D} (h : D.Live)
include h

theorem exact_bill {p : ℝ} (hv : D.ν < D.m) (hj : D.j < p)
    (hp : 0 < D.correction D.x) :
    Bill D.τ D.x (fun t => D.L.val t/(p-t)) (D.total p) := by
  have hb := (D.near_bill.mul (D.far_bill hv hj)).mul (D.extra_bill hp)
  have val (t : ℝ) (ht : D.L.val t = D.early t * D.normalized t * D.correction t) :
      D.L.val t/(p-t) = D.early t*D.pool p t*D.correction t := by
    rw [ht,pool,normalized,reserve]
    ring
  have hm := D.xz.trans D.zm
  have e₁ := val D.τ (h.value h.first D.low_τ.ne D.τa.ne D.τb.ne (D.τx.trans hm)
    D.high_start.ne')
  have e₂ := val D.x (h.value h.middle D.low_x.ne' D.ax.ne' D.bx.ne' hm D.high_mid.ne')
  refine ⟨D.τx,hb.amount,?_,?_⟩
  · simp only [e₂]
    exact hb.last
  simp only [e₁,e₂]
  exact hb.compare

theorem sum_lt {p q : ℝ} (hv : D.ν < D.m) (hj : D.j < p) (hq : p < q)
    (hp : 0 < D.correction D.x)
    (hs : D.L.val D.τ/(p-D.τ)/(q-D.τ) < D.L.val D.x/(p-D.x)/(q-D.x)) :
    D.total p < 1/(q-D.x) := by
  have hb := h.exact_bill hv hj hp
  have ht := D.xz.trans (D.zm.trans (D.mj.trans (hj.trans hq)))
  have he := (div_lt_div_iff₀ (sub_pos.mpr (D.τx.trans ht)) (sub_pos.mpr ht)).mp hs
  have hn := (mul_le_mul_of_nonneg_right hb.compare (sub_pos.mpr ht).le).trans_lt he
  rw [mul_right_comm] at hn
  replace hn := (mul_lt_mul_iff_left₀ hb.last).mp (by rwa [mul_comm (_ / _) (q-D.τ)] at hn)
  rw [lt_div_iff₀ (sub_pos.mpr ht)]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr D.τx).le
  linarith only [hn]

end Live

end
end SPR.N9.Twelve.Frame
