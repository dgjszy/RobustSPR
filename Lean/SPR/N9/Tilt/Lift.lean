import SPR.N9.Tilt.Late

/-!
# A common lower bound on the growth of the quotient and of its normalization
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



variable {p : ℝ[X]} {a b c d u y M : ℝ}

def N (p : ℝ[X]) (y t : ℝ) := p.eval t / (y - t)^2

structure Lift (p : ℝ[X]) (y c d M : ℝ) : Prop where
  mp : 0 < M
  increase : d * N p y c < c * N p y d
  gain : (M + (d - c)) * N p y c < M * N p y d

namespace Split

variable (S : Split p)

theorem rise (ha : 0 < a) (hy : a < y) (hl : S.A.m < a) (hh : 0 ≤ phi S.B y a) :
    Rising (N p y) a y := by
  have hf := ((Rising.line S.qp S.tp ha y).mul (Rising.first S.A ha hl y)).mul
    (late_rising ha hy hh)
  rw [show N p y =
    (fun t ↦ p.coeff 5 * (t+S.θ) * S.A.val t * late S.B y t) by
      funext t
      rw [N,S.equation,late,mul_div_assoc]]
  exact hf

theorem with_g {t : ℝ} (ht : 0 < t) : N p y t = t * S.g t * late S.B y t := by
  rw [N,S.at_point ht,late,mul_div_assoc]

theorem from_rate (hc : 0 < c) (hd : c < d) (hm : 0 < M) (hp : 0 < p.eval c)
    (hg : S.g c < M * S.rate c) (hl : late S.B y c < late S.B y d) :
    Lift p y c d M := by
  obtain ⟨hp',hb⟩ := S.above hc hp
  have h₁ := sub_pos.mpr hd
  have h₂ := hc.trans hd
  have h₃ := pos_of_mul_pos_right (hp'.trans hg) hm.le
  have h₄ : 0 ≤ late S.B y c := div_nonneg hb.le (sq_nonneg _)
  have h₅ := (S.slope_below hc hd)
  have h₆ := lt_of_sub_pos ((mul_pos h₃ h₁).trans_le h₅)
  refine ⟨hm,?_,?_⟩
  · rw [S.with_g hc,S.with_g h₂]
    calc
      d * (c * S.g c * late S.B y c) = c * (d * S.g c * late S.B y c) := by ring
      _ < c * (d * S.g d * late S.B y d) := by gcongr
  have hh : (M+(d-c))*S.g c < M*S.g d := by
    linarith only [mul_lt_mul_of_pos_left hg h₁,mul_le_mul_of_nonneg_left h₅ hm.le]
  rw [S.with_g hc,S.with_g h₂]
  convert show (M+(d-c))*S.g c * c * late S.B y c < M*S.g d * d * late S.B y d from
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (mul_le_mul hh.le hd.le hc.le (by have := hp'.trans h₆; positivity)) hl h₄
        (by have := hp'.trans h₆; positivity) using 1 <;> ring

end Split

theorem from_chord (ha : 0 < a) (hb : a < b) (hc : b < c) (hu : c < u)
    (hd : c < d) (hy : d < y) (hf : Rising (N p y) a y) (hp : 0 < N p y a)
    (he : N p y a / a * (u - a) < N p y b / b * (u - b)) :
    Lift p y c d (c - a + (u - b)) := by
  have ht := ha.trans hb
  have hm := sub_pos.mpr (hc.trans hu)
  have hn := sub_pos.mpr hb
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff₀ ha ht] at he
  have h₁ : N p y a * (u-a) < N p y b * (u-b) := by
    apply (mul_lt_mul_iff_left₀ ha).mp
    exact (mul_lt_mul_of_pos_left hb (mul_pos hp (sub_pos.mpr (hb.trans (hc.trans hu))))).trans he
  have h₂ : N p y a * b < N p y b * a := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith only [he,mul_pos (mul_pos hp hn) ht]
  have h₃ := hf.chord hb hc hd hy ha (by rw [add_sub_cancel]; exact h₂)
  have h₄ := hf.chord hb hc hd hy hm (by rw [sub_add_sub_cancel]; exact h₁)
  refine ⟨add_pos (sub_pos.mpr (hb.trans hc)) hm,?_,h₄⟩
  linarith only [h₃]

end
end SPR.N9.Tilt

