import SPR.General.Split.Cuts

/-!
# A root of the required parity between each consecutive pair

Ranks start at zero and end at n-2. The first interval begins at zero.
In the last interval, the actual nonzero highest coefficient of that
axis supplies the terminal sign at a sufficiently large finite point.
-/

namespace SPR.General.Split

open Polynomial WideBoxes RadiusBound Filter Set

noncomputable section

variable {n r p : ℕ} {K : RawBox n} {G : Grid ℝ (n - 2) r} {a : ℝ[X]}

theorem Separated.signed (hs : Separated G K p) (hn : 1 ≤ n) (hp : p ≤ 1)
    (hg : G.Regular) (ha : K.Contains a) (i : Fin (n - 2)) :
    0 < sign p i.val * (axisPoly p a).eval (G.d i) := by
  let s : ℝ := sign p i.val
  let x := (axisPoly p a).eval (G.d i)
  let f := part n p K.lower K.upper
  have h : |s * (x - f.value (G.d i))| ≤ f.radius (G.d i) := by
    rw [abs_mul, abs_sign, one_mul]
    exact in_interval hn hp ha (hg.1 i).le
  have he := (abs_le.mp h).1
  rw [mul_sub] at he
  have hu : 0 < s * f.value (G.d i) - f.radius (G.d i) := hs i
  change 0 < s * x
  linarith only [he, hu]

/-- On each parity, the final sign uses a strictly positive ordinary coefficient. -/
theorem axis_tail (ha : K.Contains a) (hp : p ≤ 1) (hm : 0 < (n - p) / 2) :
    ∀ᶠ t in atTop, 0 < (-1 : ℝ) ^ ((n - p) / 2) * (axisPoly p a).eval t := by
  apply tail_sign hm (axis_le hp ha.1.le)
  rw [axis_coeff hp, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  exact K.coeff_pos ha ⟨_, by omega⟩

private theorem cross_zero {f : ℝ[X]} {x y c : ℝ} (hxy : x < y)
    (hx : 0 < c * f.eval x) (hy : c * f.eval y < 0) :
    ∃ t : ℝ, x < t ∧ t < y ∧ f.eval t = 0 := by
  have hc : Continuous (fun t ↦ c * f.eval t) := continuous_const.mul f.continuous
  obtain ⟨t, ⟨ht, ht'⟩, hz⟩ := intermediate_value_Ioo' hxy.le hc.continuousOn
    (show 0 ∈ Ioo (c * f.eval y) (c * f.eval x) from ⟨hy, hx⟩)
  exact ⟨t, ht, ht', (mul_eq_zero.mp hz).resolve_left (left_ne_zero_of_mul hx.ne')⟩

/-- The physical interval of rank k described using only internal cuts. -/
def Cell (G : Grid ℝ (n - 2) r) (k : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ (∀ i, i.val < k → G.d i < x) ∧ (∀ i, k ≤ i.val → x < G.d i)

private theorem left_value (hn : 1 ≤ n) (hp : p ≤ 1) (ha : K.Contains a)
    (hg : G.Regular) (hs : Separated G K p) (j : Fin ((n - p) / 2)) :
    ∃ x, 0 ≤ x ∧ (∀ i, i.val < 2 * j.val + p → G.d i ≤ x) ∧
      (∀ i, 2 * j.val + p ≤ i.val → x < G.d i) ∧
      0 < (-1 : ℝ)^j.val * (axisPoly p a).eval x := by
  by_cases he : 2 * j.val + p = 0
  · refine ⟨0, le_rfl, fun i hi ↦ False.elim (by omega), fun i _ ↦ hg.1 i, ?_⟩
    rw [show j.val = 0 by omega, pow_zero, one_mul]
    exact axis_zero hn hp ha
  · let i : Fin (n - 2) := ⟨2 * j.val + p - 1, by omega⟩
    refine ⟨G.d i, (hg.1 i).le, fun k hk ↦ hg.2.1.monotone ?_, fun k hk ↦ hg.2.1 ?_, ?_⟩
    · change k.val ≤ 2 * j.val + p - 1
      omega
    · change 2 * j.val + p - 1 < k.val
      omega
    · have h := hs.signed hn hp hg ha i
      unfold sign at h
      rwa [show (i.val + 2 - p) / 2 = j.val by dsimp [i]; omega] at h

private theorem right_value (hn : 1 ≤ n) (hp : p ≤ 1) (ha : K.Contains a)
    (hg : G.Regular) (hs : Separated G K p) (j : Fin ((n - p) / 2))
    {x : ℝ} (hx : ∀ i, 2 * j.val + p ≤ i.val → x < G.d i) :
    ∃ y, x < y ∧ (∀ i, 2 * j.val + p ≤ i.val → y ≤ G.d i) ∧
      (-1 : ℝ)^j.val * (axisPoly p a).eval y < 0 := by
  suffices h : ∃ y, x < y ∧ (∀ i, 2 * j.val + p ≤ i.val → y ≤ G.d i) ∧
      0 < (-1 : ℝ) ^ (j.val + 1) * (axisPoly p a).eval y by
    obtain ⟨y, hy, hv, ht⟩ := h
    refine ⟨y, hy, hv, ?_⟩
    rwa [pow_succ, mul_neg_one, neg_mul, neg_pos] at ht
  by_cases he : 2 * j.val + p < n - 2
  · let i : Fin (n - 2) := ⟨_, he⟩
    refine ⟨G.d i, hx _ le_rfl, fun k hk ↦ hg.2.1.monotone hk, ?_⟩
    have h := hs.signed hn hp hg ha i
    unfold sign at h
    rwa [show (i.val + 2 - p) / 2 = j.val + 1 by dsimp [i]; omega] at h
  · have hm : (n - p) / 2 = j.val + 1 := by omega
    obtain ⟨y, hy, hv⟩ := ((eventually_gt_atTop x).and (axis_tail ha hp (by omega))).exists
    refine ⟨y, hy, fun i hi ↦ False.elim (by omega), ?_⟩
    rwa [hm] at hv

/-- The root list is obtained for an arbitrary member of the original box. -/
theorem cell_root (hn : 1 ≤ n) (hp : p ≤ 1) (ha : K.Contains a)
    (hg : G.Regular) (hs : Separated G K p) (j : Fin ((n - p) / 2)) :
    ∃ t, Cell G (2 * j.val + p) t ∧ (axisPoly p a).eval t = 0 := by
  obtain ⟨x, hx, hl, hr, hf⟩ := left_value hn hp ha hg hs j
  obtain ⟨y, hy, hu, hg⟩ := right_value hn hp ha hg hs j hr
  obtain ⟨t, ht, ht', hz⟩ := cross_zero hy hf hg
  exact ⟨t, ⟨hx.trans_lt ht, fun i hi ↦ (hl i hi).trans_lt ht,
    fun i hi ↦ ht'.trans_le (hu i hi)⟩, hz⟩

theorem Cell.lt {i j : ℕ} {x y : ℝ} (hx : Cell G i x) (hy : Cell G j y) (h : i < j)
    (hj : j ≤ n - 2) : x < y :=
  (hx.2.2 ⟨i, by omega⟩ le_rfl).trans (hy.2.1 _ h)

end

end SPR.General.Split
