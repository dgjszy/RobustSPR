import SPR.N9.FifthBox.Peak

/-!
# Soundness of the two price branches on a single closed cell
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

theorem Fits.initial_test (r : p.Fits b) (w : p.Valid) :
    down b.a (b.U-b.F) < high b.O b.s := by
  have h : p.a*(max p.U 0-p.l*p.h) < p.o*p.s := by
    rw [max_def]
    split
    · have hz := mul_nonneg p.ap.le (mul_nonneg p.lp.le p.hp)
      linarith only [hz,mul_pos p.op p.sp]
    have he := w.low
    rw [div_mul_eq_mul_div,← sub_lt_iff_lt_add,lt_div_iff₀ p.ap] at he
    linarith only [he]
  rw [← vlt]
  apply lt_of_le_of_lt (floor_prod _ _)
  apply lt_of_lt_of_le _ (r.O.mul r.room).le
  rcases le_total b.F b.U with he|he
  · rw [vsub he]
    exact lt_of_le_of_lt (mul_le_mul r.a.le (sub_le_sub r.lower.le (r.fee w).le)
      (sub_nonneg.mpr (vle.mpr he)) p.ap.le) h
  rw [Nat.sub_eq_zero_of_le he,vzero,mul_zero]
  exact mul_pos p.op p.sp

private theorem interval {y j v u g d k : ℝ}
    (_hy : 0 < y) (hv : 0 ≤ v) (hu : u ≤ y) (hd : 0 ≤ d)
    (hg : g-v ≤ d) (he : 0 ≤ k) (hj : y+k < j) :
    v*y+g*k ≤ v*j + d*(j-u) := by
  linarith only [mul_le_mul_of_nonneg_left hj.le hv,mul_le_mul_of_nonneg_right hg he,
    mul_le_mul_of_nonneg_left (show k ≤ j-u by linarith only [hu,hj]) hd]

theorem Fits.reject (r : p.Fits b) (w : p.Valid) {m j v : Nat} {x : ℝ}
    (hx : 0 < x) (hm : Lo m x)
    (hs : Hi v (p.s*p.o/x)) (hj : x/p.a+p.C*p.h < val j) :
    b.reject m j v = false := by
  have hn := div_pos hx p.ap
  have he := mul_nonneg p.cp.le p.hp
  have h₀ := (hm.div r.A p.ap).le
  have hv := div_pos (mul_pos p.sp p.op) hx
  have hy := (le_add_of_nonneg_right he).trans_lt hj
  have hu := h₀.trans_lt hy
  have hl : max p.U 0 < val v*(x/p.a)+p.l*p.h := by
    apply max_lt
    · have hb := mul_le_mul_of_nonneg_right hs.le hn.le
      have heq : p.s*p.o/x*(x/p.a) = p.o/p.a*p.s := by
        have := p.ap
        field_simp
      rw [heq] at hb
      exact w.low.trans_le (add_le_add_left hb _)
    exact add_pos_of_pos_of_nonneg (mul_pos (hv.trans_le hs.le) hn) (mul_nonneg p.lp.le p.hp)
  have hl₁ := mul_le_mul_of_nonneg_right r.lever.le he
  have h₂ : p.l/p.C*(p.C*p.h) = p.l*p.h := by have := p.cp; field_simp
  rw [h₂] at hl₁
  have ht := interval hn (nn v) h₀ (nn (b.G-v)) (vsub_ge b.G v) he hj
  have h₃ : val b.U < val (high v j + min b.F (high (b.G-v) (j-quot m b.A))) := by
    have hf := r.lower.le.trans_lt hl
    rw [vadd]
    rcases min_choice b.F (high (b.G-v) (j-quot m b.A)) with h|h
    · rw [h]
      linarith only [hf,(r.fee w).le,mul_le_mul_of_nonneg_left hy.le (nn v),ceil_prod v j]
    rw [h]
    have hd := ceil_prod (b.G-v) (j-quot m b.A)
    rw [vsub (vlt.mp hu).le] at hd
    linarith only [hf,hl₁,ht,hd,ceil_prod v j]
  simp [Cell.reject,not_le.mpr (vlt.mp hu),not_le.mpr (vlt.mp h₃)]


end Point

end
end SPR.N9.FifthBox
