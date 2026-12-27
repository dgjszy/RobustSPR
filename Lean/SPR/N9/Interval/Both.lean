import SPR.N9.Interval.Quotient

/-!
# The joint secant when neither quadratic grows as fast as the argument
-/

namespace SPR.N9.Interval

noncomputable section


open SPR.N8.Twin

variable {a b t d r : ℝ} {f g : ℝ → ℝ}

theorem Rising.slow (H : Rising f a b) (K : Rising g a b)
    (ha : 0 < a) (hr : 0 ≤ r)
    (hf : a * f b ≤ b * f a) (hg : a * g b ≤ b * g a)
    (hk : b * (b + r) * (f a * g a) ≤ a * (a + r) * (f b * g b))
    (ht : b ≤ t) (hd : t ≤ d) :
    f t * g t * (d * (d + r)) ≤ f d * g d * (t * (t + r)) := by
  let F (x : ℝ) := line f a b x * line g a b x
  have he : F a = (b - a) ^ 2 * (f a * g a) := by unfold F line; ring
  have he' : F b = (b - a) ^ 2 * (f b * g b) := by unfold F line; ring
  have hn := sub_pos.mpr H.ab
  have hp := ha.trans H.ab
  have hf' : 0 < F a := by rw [he]; exact mul_pos (sq_pos_of_pos hn) (mul_pos H.pa K.pa)
  have hcost : (b + r) * (F a / a) ≤ (a + r) * (F b / b) := by
    rw [he,he']
    field_simp
    linarith only [hk]
  have hl : b * F a ≤ a * F b := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg ha hr)
    field_simp at hcost
    linarith only [hcost,mul_pos hn (mul_pos hp hf')]
  have hu : Rising (fun x ↦ F x / x) a b := by
    let u := b * f a - a * f b
    let v := b * g a - a * g b
    apply from_ratio ha H.ab hf' hl
      (u := (f b - f a) * (g b - g a)) (v := u * (g b - g a) + v * (f b - f a))
      (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg))
    intro x
    unfold F u v line
    ring
  have hb := hp.trans_le ht
  have hc := hb.trans_le hd
  have he₁ := hu.compare (add_pos_of_pos_of_nonneg ha hr) hcost ht hd
  field_simp at he₁
  have hq : f t * g t * F d ≤ f d * g d * F t := by
    unfold F
    rw [mul_mul_mul_comm (f t),mul_mul_mul_comm (f d)]
    exact mul_le_mul (H.bound ht hd) (K.bound ht hd)
      (mul_pos (K.pos t ht) (K.lp (ht.trans hd))).le
      (mul_pos (H.pos d (ht.trans hd)) (H.lp ht)).le
  have hc' : 0 < F d := mul_pos (H.lp (ht.trans hd)) (K.lp (ht.trans hd))
  apply le_of_mul_le_mul_left _ hc'
  linarith only [mul_le_mul_of_nonneg_left he₁
      (mul_pos (H.pos d (ht.trans hd)) (K.pos d (ht.trans hd))).le,
    mul_le_mul_of_nonneg_right hq (show 0 ≤ d * (d + r) by positivity)]

theorem rising (L : Pair) (hab : a < b) (ha : 0 < L.val a)
    (hb : L.val a ≤ L.val b) : Rising L.val a b := by
  apply polynomial hab ha hb (sub_nonneg.mpr hab.le)
  intro x _
  unfold line Pair.val quad
  ring

theorem fast (L : Pair) (ha : 0 < a) (hab : a < b) (hp : 0 < L.val a)
    (hf : b * L.val a ≤ a * L.val b) : Rising (fun x ↦ L.val x / x) a b := by
  apply from_ratio (f := L.val) ha hab hp hf (u := 1) (v := -2 * L.m) L.pp.le
  intro x
  unfold Pair.val quad
  ring
end
end SPR.N9.Interval

