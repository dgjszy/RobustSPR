import SPR.N9.GapRatio.Pair

/-!
# The four factors discarded in the cell - four test
-/
namespace SPR.N9.GapRatio
noncomputable section

/-- All the remaining factors, before accounting for the two inner roots. -/
def extra (r α l j O N t : ℝ) :=
  (t - r) / t * (t - α) * ((l - t) / (j - t)) * ((O - t) / (N - t))

variable {r α l j O N u v i K : ℝ}

theorem extra_pos (hr : 0 < r) (hru : r < u) (ha : α < u)
    (huj : u < j) (hjl : j < l) (hun : u < N) (hno : N < O) :
    0 < extra r α l j O N u :=
  mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr hru) (hr.trans hru)) (sub_pos.mpr ha))
    (div_pos (sub_pos.mpr (huj.trans hjl)) (sub_pos.mpr huj)))
    (div_pos (sub_pos.mpr (hun.trans hno)) (sub_pos.mpr hun))

private theorem later (huv : u < v) (hv : v < j) (hj : j < l) :
    (l - u) / (j - u) < (l - v) / (j - v) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (huv.trans hv)) (sub_pos.mpr hv)]
  linarith only [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hj)]

theorem extra_lt (hr : 0 < r) (hru : r < u) (ha : α < u)
    (huv : u < v) (hvj : v < j) (hjl : j < l) (hvn : v < N) (hno : N < O) :
    extra r α l j O N u < extra r α l j O N v := by
  have hu := hr.trans hru
  have h₁ : (u - r) / u < (v - r) / v := by
    rw [div_lt_div_iff₀ hu (hu.trans huv)]
    linarith only [mul_pos hr (sub_pos.mpr huv)]
  have h₂ := mul_lt_mul_of_pos_right h₁ (sub_pos.mpr ha)
  have h₃ := h₂.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right huv α)
    (div_pos (sub_pos.mpr (hru.trans huv)) (hu.trans huv)))
  have h₄ := mul_lt_mul_of_pos_right h₃
    (div_pos (sub_pos.mpr ((huv.trans hvj).trans hjl)) (sub_pos.mpr (huv.trans hvj)))
  have hp := mul_pos (div_pos (sub_pos.mpr (hru.trans huv)) (hu.trans huv))
    (sub_pos.mpr (ha.trans huv))
  have h₅ := h₄.trans (mul_lt_mul_of_pos_left (later huv hvj hjl) hp)
  exact (mul_lt_mul_of_pos_right h₅
    (div_pos (sub_pos.mpr ((huv.trans hvn).trans hno)) (sub_pos.mpr (huv.trans hvn)))).trans
    (mul_lt_mul_of_pos_left (later huv hvn hno)
      (mul_pos hp (div_pos (sub_pos.mpr (hvj.trans hjl)) (sub_pos.mpr hvj))))

/-- The same positive gain reads the two inner roots from opposite sides. -/
theorem eliminate {a b w z g : ℝ}
    (hui : u < i) (hik : i < K) (hkv : K < v)
    (hp : 0 < w) (hw : w < z) (hg : 0 < g)
    (eu : a * w * (u - i) = g * (u - K)) (ev : b * z * (v - i) = g * (v - K)) :
    b < a := by
  have ha : g < a * w := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hui).le
    linarith only [eu, mul_pos hg (sub_pos.mpr hik)]
  have hb : b * z < g := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hik.trans hkv)).le
    linarith only [ev, mul_pos hg (sub_pos.mpr hik)]
  have pa := pos_of_mul_pos_left (hg.trans ha) hp.le
  exact lt_of_mul_lt_mul_right ((hb.trans ha).trans (mul_lt_mul_of_pos_left hw pa))
    (hp.trans hw).le

end
end SPR.N9.GapRatio
