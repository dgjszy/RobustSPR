import SPR.N9.FreeRows.Poles

/-!
# Return from y to n with a common secant

The two estimates in N8.Reverse567.Transfer use only positivity of
the two residues and the strict lower bound on the shift. Here the
shift retains the true first root and the signs include equality at q.
-/

noncomputable section
namespace SPR.N9.FreeRate.View
variable (V : View)

theorem yδ : V.y < V.δ := V.yp.trans V.pδ
theorem nδ : V.n < V.δ := V.ny.trans V.yδ
theorem ky : V.k < V.y := V.kn.trans V.ny

def fromLeft (t : ℝ) :=
  V.firstMass / (V.p - V.h) * ((V.p - t) / (t - V.h) - V.shift / (V.q - V.h))

def fromRight (t : ℝ) :=
  V.lastMass / (V.l - V.p) * (V.shift / (V.l - V.q) - (V.p - t) / (V.l - t))

def step :=
  (V.δ - V.n) / (V.δ - V.y) * ((V.y - V.k) / (V.n - V.k))

theorem stepGt : 1 < V.step := by
  have h₁ := (one_lt_div (sub_pos.mpr V.yδ)).mpr (sub_lt_sub_left V.ny V.δ)
  have h₂ := (one_lt_div (sub_pos.mpr V.kn)).mpr (sub_lt_sub_right V.ny V.k)
  exact h₁.trans (lt_mul_of_one_lt_right (zero_lt_one.trans h₁) h₂)

theorem stepPos : 0 < V.step := zero_lt_one.trans V.stepGt

theorem splitValue {t : ℝ} (hh : V.h < t) (hl : t < V.l) :
    V.center - V.M t = V.fromLeft t - V.fromRight t := by
  have h₁ := sub_pos.mpr V.hP
  have h₂ := sub_pos.mpr (V.hP.trans V.pq)
  have h₃ := sub_pos.mpr V.pl
  have h₄ := sub_pos.mpr V.ql
  have h₅ := sub_pos.mpr hh
  have h₆ := sub_pos.mpr hl
  rw [V.center_eq,V.m_eq (V.hp.trans hh) hh.ne hl]
  unfold slope fromLeft fromRight
  rw [← neg_sub V.p V.h,← neg_sub V.q V.h,← neg_sub t V.h]
  field_simp
  ring

theorem rightStep :
    V.fromRight V.n < V.step * V.fromRight V.y := by
  have hn := V.ny.trans V.yl
  have h₁ : (V.p-V.y)/(V.l-V.y) < (V.p-V.n)/(V.l-V.n) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr V.yl) (sub_pos.mpr hn)]
    linarith only [mul_pos (sub_pos.mpr V.ny) (sub_pos.mpr V.pl)]
  have h₂ : (V.p-V.n)/(V.l-V.n) < V.shift/(V.l-V.q) := by
    have hq := V.np'.trans V.pq
    have h₃ : V.p-V.n < V.shift := by
      exact V.shift_large
    exact div_lt_div₀ h₃ (sub_lt_sub_left hq _).le V.shift_pos.le (sub_pos.mpr V.ql)
  have hp := div_pos V.lastPos (sub_pos.mpr V.pl)
  have h₃ := mul_lt_mul_of_pos_left (sub_lt_sub_left h₁ (V.shift/(V.l-V.q))) hp
  exact h₃.trans (lt_mul_of_one_lt_left (mul_pos hp (sub_pos.mpr (h₁.trans h₂))) V.stepGt)

theorem leftStep :
    V.step * V.fromLeft V.y < V.fromLeft V.n := by
  have hy := V.yj.trans V.jp
  have hn := V.hn
  have hh := hn.trans V.ny
  have h₁ : (V.δ-V.n)/(V.δ-V.y) < (V.p-V.n)/(V.p-V.y) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr V.yδ) (sub_pos.mpr hy)]
    linarith only [mul_pos (sub_pos.mpr V.ny) (sub_pos.mpr (V.pN.trans V.Nδ))]
  have h₂ : (V.y-V.k)/(V.n-V.k) < (V.y-V.h)/(V.n-V.h) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr V.kn) (sub_pos.mpr hn)]
    linarith only [mul_pos (sub_pos.mpr V.ny) (sub_pos.mpr V.kh)]
  have h₃ : V.step * ((V.p-V.y)/(V.y-V.h)) < (V.p-V.n)/(V.n-V.h) := by
    have h₄ := mul_lt_mul_of_pos h₁ h₂ (div_pos (sub_pos.mpr V.nδ) (sub_pos.mpr V.yδ))
      (div_pos (sub_pos.mpr hh) (sub_pos.mpr hn))
    refine (mul_lt_mul_of_pos_right h₄ (div_pos (sub_pos.mpr hy) (sub_pos.mpr hh))).trans_eq ?_
    have h₅ := sub_pos.mpr hy
    have h₆ := sub_pos.mpr hh
    field_simp
  have h₄ := lt_mul_of_one_lt_left (div_pos V.shift_pos (sub_pos.mpr (V.hP.trans V.pq)))
    V.stepGt
  unfold fromLeft
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (div_pos V.firstPos (sub_pos.mpr V.hP))
  linarith only [h₃,h₄]

/-- The n-row gap is larger by a factor fixed by three actual endpoint roots. -/
theorem step_bound :
    V.step * (V.center - V.M V.y) < V.center - V.M V.n := by
  rw [V.splitValue (V.hn.trans V.ny) V.yl,
    V.splitValue V.hn (V.ny.trans V.yl)]
  linarith only [V.rightStep,V.leftStep]

end SPR.N9.FreeRate.View
end
