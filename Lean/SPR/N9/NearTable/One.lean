import SPR.N9.NearTable.Concave
import SPR.N9.NearTable.Select

/-!
# No negative one-pole obstruction on the actual even value
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open NearTable FreeTable

theorem costB : 0 < B V.n V.m := bottom_pos (V.oneK.trans V.kn) V.mp V.mp.le one_pos
theorem costG : 0 < G₀ V.n V.m := bottom_pos (V.oneK.trans V.kn) V.mp V.mp.le V.n_pos
theorem payF : F V.n V.m = B V.n V.m * V.f V.m := at_one (V.oneK.trans V.kn) V.mp
theorem payH : V.n * H V.n V.m = G₀ V.n V.m * V.atN V.m := at_high (V.oneK.trans V.kn) V.mp
theorem pay_pos' : 0 < V.f V.m := bid_pos one_pos (V.oneK.trans V.kn) V.mp V.mp.le one_pos
theorem costF : 0 < F V.n V.m := V.payF.symm ▸ mul_pos V.costB V.pay_pos'

theorem Ω_upper : V.Ω < V.n * V.δ :=
  (lt_mul_of_one_lt_left V.Ωp V.nY).trans
    (V.even_upper.trans (mul_lt_mul_of_pos_right V.γn (one_pos.trans V.δ1)))

def boundΩ := (F V.n V.m + V.b * V.δ * B V.n V.m) / F V.n V.m

theorem Ω_cut (L : V.Low) (h : 1 ≤ V.width) : V.Ω < V.boundΩ := by
  have he : ¬ V.Enough := fun e => V.far_exit L (.inl ⟨h,e⟩)
  have hh : (V.Ω - 1) * V.f V.m < V.b * V.δ := by
    apply lt_of_mul_lt_mul_left _ V.width_pos.le
    rw [← mul_assoc,← mul_assoc,← V.bz]
    exact lt_of_not_ge he
  rw [boundΩ,lt_div_iff₀ V.costF,V.payF]
  linarith only [mul_lt_mul_of_pos_right hh V.costB]

/-- The lower endpoint is δ. Above unit width the other endpoint
is supplied by failure of the full - price comparison. -/
theorem one_nonneg (L : V.Low) :
    0 ≤ onePole V.width V.z V.n V.m (V.f V.m) (V.atN V.m) V.Ω := by
  have res := (V.near_input L).result
  have hl := res.low
  rw [V.actual_near,clean] at hl
  have ha := clear_slope V.z_pos V.n_pos one_pos V.costB V.costG V.payF V.payH hl
  rw [div_one] at ha
  rcases res.high with ⟨_,ht⟩ | ⟨hc,ht⟩
  · rw [V.actual_near,clean] at ht
    have hb := clear_slope V.z_pos V.n_pos one_pos V.costB V.costG V.payF V.payH ht
    rw [div_one] at hb
    exact interpolate V.z_pos V.n_pos V.mp V.pay_pos' V.δΩ V.Ω_upper ha hb
  rw [V.actual_near,clean] at ht
  exact interpolate V.z_pos V.n_pos V.mp V.pay_pos' V.δΩ (V.Ω_cut L hc) ha
    (clear_slope V.z_pos V.n_pos V.costF V.costB V.costG V.payF V.payH ht)

end SPR.N9.FreeRate.View
end
