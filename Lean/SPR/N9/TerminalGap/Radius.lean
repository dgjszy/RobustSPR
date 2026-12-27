import SPR.N9.TerminalGap.Station

/-!
# Rational lower bounds on the geometric mean of two distances

Use a squared inequality once to keep the endpoint distances as a
product. In particular there is no need to choose their relative scale.
-/
namespace SPR.N9.TerminalGap
noncomputable section
variable {p q j m s t r : ℝ}

theorem compare_charge (hp : j < p) (hq : j < q) (ht : t < j) (_hr : 0 < r)
    (h : r ^ 2 * ((p - j) * (q - j)) ≤ (j - t) ^ 2) :
    (1 + r) ^ 2 * charge p q t ≤ charge p q j := by
  let x := p-j
  let y := q-j
  let d := j-t
  have hx : 0 < x := sub_pos.mpr hp
  have hy : 0 < y := sub_pos.mpr hq
  have hd : 0 < d := sub_pos.mpr ht
  change r^2*(x*y) ≤ d^2 at h
  have h₁ : 2*r*(x*y) ≤ d*(x+y) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_nonneg (sq_nonneg d) (sq_nonneg (x-y)),
      mul_le_mul_of_nonneg_left h (mul_pos hx hy).le]
  unfold charge
  rw [mul_one_div,div_le_div_iff₀
    (mul_pos (sub_pos.mpr (ht.trans hp)) (sub_pos.mpr (ht.trans hq))) (mul_pos hx hy),
    show p-t = x+d by unfold x d; ring,show q-t = y+d by unfold y d; ring]
  change (1+r)^2*(x*y) ≤ 1*((x+d)*(y+d))
  linarith only [h₁,h]

def Room (p q j m s : ℝ) :=
  (p-j)*(q-j) ≤ (j-m)^2 → charge p q j < 2*charge p q m + 9*charge p q s

theorem basic (hp : j < p) (hq : p < q) (hm : m < j) (hs : s < m)
    (h : Room p q j m s) : 9 * (j-m)^2 < 49 * ((p-j)*(q-j)) := by
  by_contra! h₀
  have h₁ := compare_charge hp (hp.trans hq) hm (by norm_num : (0:ℝ) < 7/3)
    (by linarith only [h₀])
  have h₂ := cost_lt hs (hm.trans hp) hq
  have h₃ := h (by linarith only [h₀,sq_nonneg (j-m)])
  have h₄ : 0 < charge p q m := one_div_pos.mpr
    (mul_pos (sub_pos.mpr (hm.trans hp)) (sub_pos.mpr (hm.trans (hp.trans hq))))
  linarith only [h₁,h₂,h₃,h₄]

theorem far (hp : j < p) (hq : p < q) (hm : m < j) (hs : s < m)
    (h : Room p q j m s) (hf : 13 * (j - m) ≤ 4 * (j - s)) :
    (j - m) ^ 2 < (p - j) * (q - j) := by
  by_contra! h₀
  have h₁ := compare_charge hp (hp.trans hq) hm zero_lt_one (by simpa using h₀)
  have h₄ := pow_le_pow_left₀ (show 0 ≤ 13*(j-m) by linarith) hf 2
  have h₂ := compare_charge hp (hp.trans hq) (hs.trans hm) (by norm_num : (0:ℝ) < 13/4)
    (by linarith only [h₀,h₄])
  have h₃ := one_div_pos.mpr (mul_pos (sub_pos.mpr hp) (sub_pos.mpr (hp.trans hq)))
  change 0 < charge p q j at h₃
  linarith only [h₁,h₂,h₃,h h₀]

end
end SPR.N9.TerminalGap
