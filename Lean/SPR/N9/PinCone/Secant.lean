import SPR.N9.PinCone.Chord

/-!
# A secant across the weak root

For a function of the form affine + (t-h) u(t) with u monotone, the
secant over d < h < j lies above inside and below outside. We keep the
product of the two signs to avoid case splits at the ends of the secant.
-/
namespace SPR.N9.PinCone
open Set Shift Polynomial
noncomputable section
variable {s p q d j h t : ℝ} {u : ℝ → ℝ}

def gap (f : ℝ → ℝ) (d j t : ℝ) :=
  (j-d) * f t - ((j-t) * f d + (t-d) * f j)

def rate (f : ℝ → ℝ) (x y : ℝ) := (x-y) * (f x - f y)

theorem positive_rate (f : ℝ → ℝ) (hf : StrictMonoOn f (Ioo s p))
    {x y : ℝ} (hx : x ∈ Ioo s p) (hy : y ∈ Ioo s p) (hn : x ≠ y) :
    0 < rate f x y := by
  rcases hn.lt_or_gt with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hf hx hy h))
  exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hf hy hx h))

theorem sign_identity (f : ℝ → ℝ) (d j h t : ℝ) :
    (t-d) * (t-j) * gap (fun z => (z-h) * f z) d j t =
      (h-d)*(t-j)^2 * rate f t d + (j-h)*(t-d)^2 * rate f t j := by
  unfold gap rate
  ring

theorem sign_strict (hf : StrictMonoOn u (Ioo s p))
    (hd : d ∈ Ioo s p) (hj : j ∈ Ioo s p) (hdh : d < h) (hhj : h < j)
    (ht : t ∈ Ioo s p) (nd : t ≠ d) (nj : t ≠ j) :
    0 < (t-d) * (t-j) * gap (fun z => (z-h) * u z) d j t := by
  rw [sign_identity]
  exact add_pos
    (mul_pos (mul_pos (sub_pos.mpr hdh) (sq_pos_of_ne_zero (sub_ne_zero.mpr nj)))
      (positive_rate u hf ht hd nd))
    (mul_pos (mul_pos (sub_pos.mpr hhj) (sq_pos_of_ne_zero (sub_ne_zero.mpr nd)))
      (positive_rate u hf ht hj nj))

theorem Strong.later (hu : Strong s p u) (hpq : p < q) :
    StrictMonoOn (fun t => (q-t)*u t) (Ioo s p) := by
  intro x hx y hy hxy
  have f := hu.discount hx hy hxy.le
  have g := mul_lt_mul_of_pos_left (hu.strict hx hy hxy) (sub_pos.mpr hpq)
  dsimp only at f ⊢
  linear_combination f + g

variable {D : Data} {M : ℝ[X]}

def paid (M : ℝ[X]) (p q t : ℝ) := (q-t) * ratio M p q t

theorem Rising.side (hR : Rising D M p q) (hpq : p < q)
    (hd : d ∈ Ioo 0 p) (hj : j ∈ Ioo 0 p)
    (hdh : d < D.w 6) (hhj : D.w 6 < j)
    (ht : t ∈ Ioo 0 p) (nd : t ≠ d) (nj : t ≠ j) :
    0 < (t-d) * (t-j) * gap (paid M p q) d j t := by
  obtain ⟨c,u,hc,hu,e⟩ := hR
  have hh := sign_strict (hu.later hpq) hd hj hdh hhj ht nd nj
  have he : gap (paid M p q) d j t =
      gap (fun x => (x-D.w 6) * ((q-x)*u x)) d j t := by
    unfold gap paid
    rw [e _ ht,e _ hd,e _ hj]
    ring
  rw [he]
  exact hh

end
end SPR.N9.PinCone
