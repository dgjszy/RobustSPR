import SPR.N9.Chord12.Cubic

/-!
# One ratio at three marked locations
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

structure Track (a b c : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < f b
  early : f b ≤ f a
  late : f b ≤ f c

theorem Track.mul (u : Track a b c f) (v : Track a b c g) :
    Track a b c (fun t => f t*g t) :=
  ⟨mul_pos u.pos v.pos,
    mul_le_mul u.early v.early v.pos.le (u.pos.le.trans u.early),
    mul_le_mul u.late v.late v.pos.le (u.pos.le.trans u.late)⟩

def ratio (p q t : ℝ) := (t-q)/(t-p)

theorem Track.same {p q : ℝ} (ha : a < p) (hp : p < q) (hb : q < b) (hc : b < c) :
    Track a b c (ratio p q) := by
  have hh := hp.trans hb
  refine ⟨div_pos (sub_pos.mpr hb) (sub_pos.mpr hh),?_,?_⟩
  · unfold ratio
    rw [← neg_sub q a,← neg_sub p a,neg_div_neg_eq]
    exact le_trans ((div_le_one (sub_pos.mpr hh)).mpr (sub_le_sub_left hp.le _))
      ((one_le_div (sub_pos.mpr ha)).mpr (sub_le_sub_right hp.le _))
  unfold ratio
  rw [div_le_div_iff₀ (sub_pos.mpr hh) (sub_pos.mpr (hh.trans hc))]
  linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hc)]

theorem Track.across {p q : ℝ} (ha : a < b) (hb : b < q) (hp : q < p) (hc : p < c) :
    Track a b c (ratio p q) := by
  have hh := hb.trans hp
  unfold ratio
  rw [show (fun t => (t-q)/(t-p)) = fun t => (q-t)/(p-t) by
    ext t; rw [← neg_sub q t,← neg_sub p t,neg_div_neg_eq]]
  refine ⟨div_pos (sub_pos.mpr hb) (sub_pos.mpr hh),step_ratio ha hb hp,?_⟩
  rw [← neg_sub c q,← neg_sub c p,neg_div_neg_eq]
  exact le_trans ((div_le_one (sub_pos.mpr hh)).mpr (sub_le_sub_right hp.le _))
    ((one_le_div (sub_pos.mpr hc)).mpr (sub_le_sub_left hp.le _))

end
end SPR.N9.Chord12
