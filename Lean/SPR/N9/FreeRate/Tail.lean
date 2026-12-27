import SPR.N9.FreeRate.Ratio

/-!
# Two readings of the same high-root bound at the actual seventh contact
-/

noncomputable section
namespace SPR.N9.FreeRate

namespace View
variable (V : View) {T : ℝ}

theorem n_pos : 0 < V.n := one_pos.trans (V.oneK.trans V.kn)
theorem y_pos : 0 < V.y := V.n_pos.trans V.ny
theorem pay_pos : 0 < V.N * V.odd V.y := by
  rw [← V.rate_at _ V.y_pos]
  exact V.pair.rate_pos V.y_pos

/-- The normalized high - root charge. -/
def high (T : ℝ) := bid 1 V.n V.m T V.n * ((V.n - 1 + V.m) / (V.n - 1))

theorem high_y (hT : 0 ≤ T) (ht : T ≤ max V.τ V.m) :
    V.high T / V.n < V.N * V.odd V.y * (V.y - V.A) / (V.y * (V.n - V.k)) := by
  refine (div_lt_div_of_pos_right (V.rates hT ht).2.2 V.n_pos).trans ?_
  have hn := V.n_pos
  have hy := V.y_pos
  have hk := sub_pos.mpr V.kn
  rw [div_lt_div_iff₀ hn (by positivity),← sub_pos]
  have he : 0 < V.N * V.odd V.y * V.A * (V.y - V.n) :=
    mul_pos (mul_pos V.pay_pos V.Ap) (sub_pos.mpr V.ny)
  convert he using 1
  field_simp
  ring

theorem high_h (hT : 0 ≤ T) (ht : T ≤ max V.τ V.m) :
    (V.n - V.h) * V.high T < V.N * V.odd V.y * (V.y - V.h) * (V.y - V.A) / (V.y - V.k) := by
  have ha := sub_pos.mpr ((V.Av.trans V.v1).trans (V.oneK.trans V.kn))
  have hk := sub_pos.mpr V.kn
  have hy := sub_pos.mpr (V.kn.trans V.ny)
  refine (mul_lt_mul_of_pos_left (V.rates hT ht).2.2 (sub_pos.mpr V.hn)).trans ?_
  rw [lt_div_iff₀ hy, ← sub_pos]
  have he : 0 < V.N * V.odd V.y * (V.y - V.n)*
      ((V.y - V.h) * (V.n - V.k) + (V.h - V.k) * (V.n - V.A)) / (V.n - V.k) :=
    div_pos (mul_pos (mul_pos V.pay_pos (sub_pos.mpr V.ny))
      (add_pos (mul_pos (sub_pos.mpr (V.hn.trans V.ny)) hk)
        (mul_pos (sub_pos.mpr V.kh) ha))) hk
  convert he using 1
  field_simp
  ring

end View

end SPR.N9.FreeRate
end
