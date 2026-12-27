import SPR.N9.Quartet.Tests

/-!
# The four positive roots leave one increasing linear factor
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

structure Shape {L : Frame} {I : Plot L} {P : Bridge I} (K : Remainder P) where
  f : ℝ
  g : ℝ
  k : ℝ
  θ : ℝ
  b : ℝ
  fp : 0 < f
  ft : f < L.τ
  tg : L.τ < g
  gb : g < I.β
  bk : I.β < k
  ko : k < I.Ω
  wt : L.w < θ
  tw : θ < I.W
  bp : 0 < b
  eq : ∀ t, K.C t = (t - f) * (t - g) * (t - k) * (θ - t) * ((1 + L.W.coeff 4) * t + b)

theorem Remainder.shape {L : Frame} {I : Plot L} {P : Bridge I} (K : Remainder P) :
    Nonempty (Shape K) := by
  obtain ⟨f,fp,ft,hf⟩ := K.form.root L.τp K.zero K.start
  obtain ⟨g,tg,gb,hg⟩ := K.form.down I.τβ K.start K.beta
  obtain ⟨k,bk,ko,hk⟩ := K.form.root I.βΩ K.beta K.omega
  obtain ⟨θ,wt,tw,ht⟩ := K.form.down I.wW K.finish K.distant
  obtain ⟨r,hr,he⟩ := Form.four (n := 1) K.form hf hg hk ht
    (ft.trans tg) (gb.trans bk) (ko.trans (I.Ωw.trans wt))
  refine ⟨⟨f,g,k,θ,-r 0,fp,ft,tg,gb,bk,ko,wt,tw,?_,?_⟩⟩
  · have h := K.zero
    rw [he] at h
    exact neg_pos.mpr (neg_of_mul_neg_right h (mul_pos
      (mul_pos_of_neg_of_neg (sub_neg.mpr fp) (sub_neg.mpr (L.τp.trans tg)))
      (mul_pos_of_neg_of_neg (sub_neg.mpr (I.βp.trans bk)) (sub_neg.mpr (L.wp.trans wt)))).le)
  intro t
  rw [he,hr.affine]
  ring

namespace Shape

variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)

include F

theorem rise {t : ℝ} (h : I.Ω < t) (ht : t < L.w) : 0 < K.C t := by
  have hu := I.βΩ.trans h
  rw [F.eq]
  exact mul_pos (mul_pos (mul_pos
    (mul_pos (sub_pos.mpr (F.ft.trans (I.τβ.trans hu))) (sub_pos.mpr (F.gb.trans hu)))
    (sub_pos.mpr (F.ko.trans h))) (sub_pos.mpr (ht.trans F.wt)))
    (add_pos (mul_pos Plot.ζp (I.βp.trans hu)) F.bp)

end Shape

end
end SPR.N9.Quartet

