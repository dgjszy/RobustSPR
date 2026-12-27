import SPR.N8.Fourth.Log
import SPR.N8.Horizontal.Data

/-!
# Taking the slope at either upper contact

At a minimum of the sum the two nonzero summands have equal relative
derivatives. This also applies at a higher multiplicity zero.
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Middle Horizontal Filter Topology

/-- A relative derivative, used only for multiplication. -/
def Rate (t : ℝ) (f : ℝ → ℝ) (a : ℝ) := HasDerivAt f (f t*a) t

namespace Rate
variable {t a b : ℝ} {f h : ℝ → ℝ}

theorem mul (hf : Rate t f a) (hh : Rate t h b) :
    Rate t (fun x => f x * h x) (a + b) := by
  unfold Rate at *
  convert hf.mul hh using 1
  ring

theorem square (hf : Rate t f a) : Rate t (fun x => f x ^ 2) (2 * a) := by
  simpa only [pow_two,two_mul] using hf.mul hf

theorem linear (he : t ≠ a) : Rate t (fun x => a - x) (1 / (t - a)) := by
  unfold Rate
  convert (hasDerivAt_id' t).const_sub a using 1
  field_simp
  ring

theorem constant (k : ℝ) : Rate t (fun _ => k) 0 := by
  simpa [Rate] using hasDerivAt_const t k

theorem equal (hf : Rate t f a) (hh : Rate t h b)
    (hm : IsLocalMin (fun z => f z + h z) t)
    (hz : f t + h t = 0) (hp : 0 < f t) : a = b := by
  unfold Rate at hf hh
  have he := hm.hasDerivAt_eq_zero (hf.add hh)
  apply mul_left_cancel₀ hp.ne'
  linear_combination he - b*hz

end Rate

namespace Touch

variable {S Q : ℝ[X]} (P : Horizontal.Data S Q)

theorem contact {t : ℝ} (hc : P.c < t) (hd : t < P.d) (hz : S.eval t = 0) :
    g P.D t = 2 / (t - P.a) + 2 / (t - P.b) - 1 / (t - P.c) + 1 / (P.d - t)-
      2 / (P.w - t) - 2 / (P.y - t) + 1 / (P.j - t) := by
  have ht := P.cp.trans hc
  have ha := P.ac.trans hc
  have hb := P.bc.trans hc
  have hw := hd.trans P.toLayout.dw
  have hy := hd.trans P.dy
  have hj := hy.trans P.yj
  have hq : Rate t (fun z => Q.eval z)
      (0+2*(1/(t-P.a))+2*(1/(t-P.b))+2*(1/(t-P.w))+2*(1/(t-P.y))) := by
    simp_rw [P.first]
    exact ((((Rate.constant _).mul (Rate.linear ha.ne').square).mul
      (Rate.linear hb.ne').square).mul (Rate.linear hw.ne).square).mul (Rate.linear hy.ne).square
  have h₀ : Rate t (fun z => z) (1/t) := by
    unfold Rate
    rw [mul_one_div,div_self ht.ne']
    exact hasDerivAt_id' _
  have h₁ : Rate t (fun z => P.D.eval z) (Middle.slope P.D t) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (P.dw.pos t ht).ne']
    exact P.D.hasDerivAt t
  have h₂ := (h₀.mul ((Rate.constant P.m).mul (((Rate.linear hc.ne').mul
    (Rate.linear hd.ne)).mul (Rate.linear hj.ne)))).mul h₁
  have hm : IsLocalMin (fun z => Q.eval z+z*(P.m*third P.toLayout z)*P.D.eval z) t := by
    simp_rw [← P.gap]
    filter_upwards [lt_mem_nhds ht] with z h
    simp only [hz]
    exact P.nonneg z h
  have pos : 0 < Q.eval t := by
    rw [P.first,P.also]
    exact mul_pos (mul_pos (mul_pos (mul_pos P.positive (sq_pos_of_ne_zero
      (sub_ne_zero.mpr ha.ne))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hb.ne)))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hw.ne'))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.ne'))
  have he := hq.equal h₂ hm ((P.gap t).symm.trans hz) pos
  rw [← neg_sub P.w t,← neg_sub P.y t,← neg_sub P.d t,← neg_sub P.j t] at he
  simp only [div_neg] at he
  unfold g
  linear_combination -he

end Touch

end
end SPR.N8.Fourth
