import SPR.N8.Head.Layout
import SPR.N8.Head.Read
import SPR.N8.ThreePairs.Comparison

/-!
# The early distance product from the two 11 contacts

Eliminate the first lower odd endpoint with the two exact equations.
Strictness in the final gap comparison already follows from the first
weak even root being to the right of zero.
-/

namespace SPR.N8.Head

open Polynomial SPR.General SPR.General.RadiusBound View Chord

noncomputable section

variable {K : Box 8} {W : Witness K} {d : Bool} {a b u v x y r c s m h j l : ℝ}
  (z : Layout W d a b u v x y r c s m h j l) {P Q S J : ℝ[X]}

include z

private theorem paired (hf : Middle.Four P r s h l) (hn : P ≠ 0) :
    Chord.dist a b r * Chord.dist a b u * Chord.dist a b v * Chord.dist a b (W.band d 4 true) *
      Chord.dist a b j * ratio a b (H K d false) ≤ ratio a b P * ratio a b (E K d true) := by
  rw [ratio_four hn hf.degree hf.rs hf.sh hf.hk hf.first hf.second hf.third hf.fourth,
    W.ratio_odd,W.ratio_even]
  let B := W.band d
  have h₁ : B 0 true < B 1 false := W.band_lt d (by decide)
  have h₂ : B 3 true < B 3 false := W.band_lt d (by decide)
  have h₃ : B 5 false < B 5 true := W.band_lt d (by decide)
  have h₄ : B 3 true < B 5 false := W.band_lt d (by decide)
  have hbk := z.bu.trans (z.uv.trans z.vk)
  have f₁ := right z.ab z.bu z.uf.le
  have f₂ := right z.ab (z.bu.trans z.uv) z.vs.le
  have f₃ := right z.ab (z.bg.trans_le z.gj) z.last
  have f₄ := inside z.af h₁.le z.ob
  have f₅ := right z.ab (hbk.trans h₂) z.third
  have f₆ := right z.ab (hbk.trans h₄) (h₃.le.trans z.nl)
  let f := Chord.dist a b
  have he : f r * f u * f v * f (B 4 true) * f j * (f (B 1 false) * f (B 3 false) * f (B 5 false)) ≤
      f r * f (B 2 true) * f s * f (B 4 true) * f (B 6 true) * (f (B 0 true) * f h * f l) := by
    gcongr
    all_goals first | assumption | unfold f Chord.dist; positivity
  dsimp only [f,B] at he
  convert he using 1
  ring

private theorem strict_gap (he : Chord.dist a b r * Chord.dist a b u * Chord.dist a b v *
    Chord.dist a b (W.band d 4 true) * Chord.dist a b j ≤
      b / a * (Chord.dist a b c * Chord.dist a b m * Chord.dist a b j)) :
    Chord.dist a b u * Chord.dist a b v < Chord.dist a b c := by
  have hb := z.ap.trans z.ab
  have hr : b/a < Chord.dist a b r := by
    rw [Chord.dist,abs_of_pos (sub_pos.mpr z.ra),abs_of_pos (sub_pos.mpr (z.ra.trans z.ab)),
      div_lt_div_iff₀ z.ap (sub_pos.mpr z.ra)]
    linarith only [mul_pos z.first (sub_pos.mpr z.ab)]
  have hc := (Middle.dist_small z.ab z.bc).1
  have hm := z.bc.trans (z.cx.trans (z.xy.trans z.ym))
  have hd := right z.ab hm z.mg.le
  have hg := (Middle.dist_small z.ab z.bg).1
  have hj := (Middle.dist_small z.ab (z.bg.trans_le z.gj)).1
  have ht := mul_lt_mul_of_pos_right hr (mul_pos (mul_pos hc hg) hj)
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc.le) hj.le) (div_pos hb z.ap).le
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos (Middle.dist_pos z.ra z.ab) hg) hj).le
  linarith only [he,ht,hs]

/-- Return both bounds without discarding the third even or third odd root. -/
theorem early_full (hf : Middle.Four P r s h l) (hd : Q.natDegree ≤ 3)
    (hc : Q.eval c = 0) (hm : Q.eval m = 0) (hj : Q.eval j = 0)
    (ea : P.eval a * (E K d true).eval a + a * Q.eval a * (H K d false).eval a = 0)
    (eb : P.eval b * (E K d true).eval b + b * Q.eval b * (H K d false).eval b = 0)
    (sa : S.eval a = a * Q.eval a * (D K d).eval a)
    (sb : S.eval b = b * Q.eval b * (D K d).eval b)
    (qa : 0 < Q.eval a) (qb : 0 < Q.eval b)
    (ga : 0 < (H K d false).eval a) (gb : (H K d false).eval b < 0)
    (hw : Middle.Width (D K d)) (hs : Split S J u v) :
    (Chord.dist a b r * Chord.dist a b u * Chord.dist a b v *
      Chord.dist a b (W.band d 4 true) * Chord.dist a b j ≤ ratio a b S) ∧
    value J r (W.band d 4 true) j a * (c - a) <
      value J r (W.band d 4 true) j b * (c - b) ∧
      (u - c) * (v - c) < (c - a) * (c - b) := by
  have hb := z.ap.trans z.ab
  have hn : P ≠ 0 := by
    intro h
    simp only [h,eval_zero,zero_mul,zero_add] at ea
    exact (mul_pos (mul_pos z.ap qa) ga).ne' ea
  have hq : Q ≠ 0 := by intro h; simp [h] at qa
  have ht : 0 < ratio a b (H K d false) :=
    div_pos (abs_pos.mpr gb.ne) (abs_pos.mpr ga.ne')
  have he := paired z hf hn
  rw [ratio_cancel z.ap hb ea eb,← mul_assoc (b/a),mul_le_mul_iff_left₀ ht] at he
  have h₁ := hw.pos _ z.ap
  have h₂ := hw.pos _ hb
  have ha' := mul_pos (mul_pos z.ap qa) h₁
  have hb' := mul_pos (mul_pos hb qb) h₂
  have h₃ : b / a * ratio a b Q ≤ ratio a b S := by
    rw [ratio,ratio,sa,sb,abs_of_pos ha',abs_of_pos hb',abs_of_pos qa,abs_of_pos qb,
      mul_div_mul_comm,mul_div_mul_comm]
    exact le_mul_of_one_le_right ((mul_pos (div_pos hb z.ap) (div_pos qb qa)).le)
      ((one_le_div h₁).mpr (hw.mono z.ap.le z.ab.le))
  refine ⟨he.trans h₃,?_⟩
  apply early hs z.first z.ra z.ab z.bc z.cu z.uv z.bg z.gj (sa.trans_gt ha') (he.trans h₃)
  rw [ratio_triple hq hd (z.cx.trans (z.xy.trans z.ym)) (z.mh.trans z.hj) hc hm hj] at he
  exact strict_gap z he

/-- Return both bounds without discarding the third even or third odd root. -/
theorem early_bounds (hf : Middle.Four P r s h l) (hd : Q.natDegree ≤ 3)
    (hc : Q.eval c = 0) (hm : Q.eval m = 0) (hj : Q.eval j = 0)
    (ea : P.eval a * (E K d true).eval a + a * Q.eval a * (H K d false).eval a = 0)
    (eb : P.eval b * (E K d true).eval b + b * Q.eval b * (H K d false).eval b = 0)
    (sa : S.eval a = a * Q.eval a * (D K d).eval a)
    (sb : S.eval b = b * Q.eval b * (D K d).eval b)
    (qa : 0 < Q.eval a) (qb : 0 < Q.eval b)
    (ga : 0 < (H K d false).eval a) (gb : (H K d false).eval b < 0)
    (hw : Middle.Width (D K d)) (hs : Split S J u v) :
    value J r (W.band d 4 true) j a * (c - a) <
      value J r (W.band d 4 true) j b * (c - b) ∧
      (u - c) * (v - c) < (c - a) * (c - b) := by
  exact (early_full z hf hd hc hm hj ea eb sa sb qa qb ga gb hw hs).2

end
end SPR.N8.Head
