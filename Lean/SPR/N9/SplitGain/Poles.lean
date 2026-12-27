import SPR.N9.SplitGain.Transfer

/-!
# Two positive low residues and a strictly falling high remainder
-/

namespace SPR.N9.SplitGain

noncomputable section

def ψ (d k h t : ℝ) := (d - t) / ((k - t) * (h - t))

def low (r c s d k h : ℝ) := r * (c - r) / (s - r) * ψ d k h r
def second (r c s d k h : ℝ) := s * (s - c) / (s - r) * ψ d k h s

def tail (r c s d k h t : ℝ) :=
  ((h - d) / (h - t) * fraction h c r s - (k - d) / (k - t) * fraction k c r s) / (h - k)

variable {r c s u v d k h t : ℝ}

theorem positive_ψ (ht : t < d) (hd : d < k) (hk : k < h) : 0 < ψ d k h t :=
  div_pos (sub_pos.mpr ht) (mul_pos (sub_pos.mpr (ht.trans hd))
    (sub_pos.mpr ((ht.trans hd).trans hk)))

theorem expand_ψ (d : ℝ) (ht : t < k) (hk : k < h) :
    ψ d k h t = ((h - d) / (h - t) - (k - d) / (k - t)) / (h - k) := by
  have hx := sub_pos.mpr ht
  have hy := sub_pos.mpr hk
  have hz := sub_pos.mpr (ht.trans hk)
  unfold ψ
  field_simp
  ring

private theorem across (hr : r < s) (ha : r ≠ t) (hb : s ≠ t) (c : ℝ) :
    fraction t c r s =
      1 + r * (c - r) / (s - r) / (t - r) + s * (s - c) / (s - r) / (t - s) := by
  have h₁ := sub_ne_zero.mpr ha.symm
  have h₂ := sub_ne_zero.mpr hb.symm
  have h₃ := sub_pos.mpr hr
  unfold fraction
  field_simp
  ring

private theorem factor {p : ℝ} (hr : r < s) (hs : s < p)
    (ha : r ≠ t) (hb : s ≠ t) (ht : t < p) (c d : ℝ) :
    (p - d) / (p - t) * fraction t c r s =
      r * (c - r) / (s - r) / (t - r) * ((p - d) / (p - r)) +
      s * (s - c) / (s - r) / (t - s) * ((p - d) / (p - s)) +
      (p - d) / (p - t) * fraction p c r s := by
  have aux {a : ℝ} (ht' : a ≠ t) (ha' : a < p) :
      (p - d) / (p - t) / (t - a) =
        1 / (t - a) * ((p - d) / (p - a)) + (p - d) / (p - t) / (p - a) := by
    have h₁ := sub_pos.mpr ht
    have h₂ := sub_ne_zero.mpr ht'.symm
    have h₃ := sub_pos.mpr ha'
    field_simp
    ring
  rw [across hr ha hb,split hr hs]
  linear_combination (r * (c - r) / (s - r)) * aux ha (hr.trans hs) +
    (s * (s - c) / (s - r)) * aux hb hs

theorem decompose (hr : r < s) (hs : s < k) (ha : r ≠ t) (hb : s ≠ t)
     (ht : t < k) (hk : k < h) (c d : ℝ) :
    fraction t c r s * ψ d k h t =
      low r c s d k h / (t - r) + second r c s d k h / (t - s) + tail r c s d k h t := by
  rw [low,second,tail,expand_ψ d ht hk,expand_ψ d (hr.trans hs) hk,
    expand_ψ d hs hk]
  linear_combination (factor hr (hs.trans hk) ha hb (ht.trans hk) c d -
    factor hr hs ha hb ht c d) / (h - k)

theorem poles (hr : r < s) (hs : s < t) (ht : t < k) (hk : k < h) (c d : ℝ) :
    fraction t c r s * ψ d k h t =
      low r c s d k h / (t - r) + second r c s d k h / (t - s) + tail r c s d k h t :=
  decompose hr (hs.trans ht) (hr.trans hs).ne hs.ne ht hk c d

theorem fall (hr : 0 ≤ r) (hc : r < c) (hs : c < s) (hu : s < u) (hv : u < v)
    (hd : v < d) (hk : d < k) (hh : k < h)
    (ht : tilt c r s v d h < tilt c r s v d k) :
    tail r c s d k h v < 0 ∧ tail r c s d k h v < tail r c s d k h u := by
  have hvk := hd.trans hk
  have hvh := hvk.trans hh
  have hp := sub_pos.mpr hh
  have ht₀ := (change hr hc hs (hu.trans hv) hd (hk.trans hh)).1
  have he (t : ℝ) (hk' : t < k) : tail r c s d k h t =
      ((h - v) / (h - t) * tilt c r s v d h - (k - v) / (k - t) * tilt c r s v d k) / (h - k) := by
    have h₁ := sub_pos.mpr hvh
    have h₂ := sub_pos.mpr hvk
    rw [tail,tilt,tilt]
    field_simp
  rw [he v hvk,he u (hv.trans hvk),div_self (sub_pos.mpr hvh).ne',
    div_self (sub_pos.mpr hvk).ne',one_mul,one_mul]
  refine ⟨div_neg_of_neg_of_pos (sub_neg.mpr ht) hp, (div_lt_div_iff_of_pos_right hp).mpr ?_⟩
  have h₁ := sub_pos.mpr (hv.trans hvk)
  have h₂ := sub_pos.mpr (hv.trans hvh)
  have h₃ : (k - v) / (k - u) < (h - v) / (h - u) := by
    rw [div_lt_div_iff₀ h₁ h₂]
    linarith only [mul_pos (sub_pos.mpr hv) hp]
  have h₄ : 0 < 1 - (h - v) / (h - u) :=
    sub_pos.mpr ((div_lt_one h₂).mpr (sub_lt_sub_left hv h))
  linarith only [mul_lt_mul_of_pos_left ht h₄,mul_lt_mul_of_pos_right h₃ (ht₀.trans ht)]

end
end SPR.N9.SplitGain

