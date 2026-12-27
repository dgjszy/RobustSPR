import SPR.N9.OuterPair.Algebra

/-!
# Removing the common growth of the two true readings

The remaining function decreases strictly on the full interval containing
the two readings. This keeps the longer distance in the eventual bound.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 Fourth
variable (C : Chart)

def outerPrice (t : ℝ) := (t - C.τ) ^ 2 * (t - C.y) / (t - C.h)

def priceRate (t : ℝ) := 2 / (t - C.τ) + 1 / (t - C.y) - 1 / (t - C.h)

theorem price_pos {t : ℝ} (ht : C.h < t) : 0 < C.outerPrice t :=
  div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr (C.τh.trans ht)))
    (sub_pos.mpr (C.yh.trans ht))) (sub_pos.mpr ht)

private theorem inv {a b t : ℝ} (ha : a < b) (hb : b < t) :
    1 / (t - a) < 1 / (t - b) :=
  one_div_lt_one_div_of_lt (sub_pos.mpr hb) (sub_lt_sub_left ha _)

theorem price_drop {t : ℝ} (ht : C.outside t) :
    C.bill t - C.discount t + C.priceRate t < 0 := by
  have ha := inv C.ατ (C.τh.trans ht.1)
  have hk := inv C.ky (C.yh.trans ht.1)
  have hi := inv (C.iu.trans (C.uv.trans (C.vd.trans C.dx))) (C.xh.trans ht.1)
  have hs := inv (C.sd.trans C.dx) (C.xh.trans ht.1)
  have hl : 1 / (t - C.l) < 0 := one_div_neg.mpr (sub_neg.mpr (ht.2.trans (C.δp.trans C.pl)))
  have hn : 1 / (t - C.n) < 0 := one_div_neg.mpr (sub_neg.mpr (ht.2.trans C.δn))
  have hr := inv C.τr (C.ry.trans (C.yh.trans ht.1))
  unfold bill discount priceRate
  rw [show 2 / (t - C.τ) = 2 * (1 / (t - C.τ)) by ring]
  linarith only [ha, hk, hi, hs, hl, hn, hr]

private theorem rate_linear {a t : ℝ} (h : a < t) :
    Rate t (fun u => u - a) (1 / (t - a)) := by
  unfold Rate
  rw [mul_one_div, div_self (sub_pos.mpr h).ne']
  exact (hasDerivAt_id' t).sub_const a

theorem price_rate {t : ℝ} (ht : C.h < t) : Rate t C.outerPrice (C.priceRate t) := by
  have h := (rate_linear (C.τh.trans ht)).square.mul (rate_linear (C.yh.trans ht))
  have d := rate_linear ht
  unfold Rate at h d ⊢
  have hn := (sub_pos.mpr ht).ne'
  convert! h.div d hn using 1
  unfold outerPrice priceRate
  field_simp

theorem reduced_negative {t : ℝ} (ht : C.outside t) :
    ∃ v < 0, HasDerivAt (fun u => C.evenQuote u * C.outerPrice u) v t := by
  have h : Rate t C.evenQuote (C.bill t - C.discount t) := C.change_rate ht
  have hp : 0 < C.evenQuote t := div_pos (C.even_pos ht) (C.blade_pos ht.1)
  exact ⟨_, mul_neg_of_pos_of_neg (mul_pos hp (C.price_pos ht.1)) (C.price_drop ht),
    h.mul (C.price_rate ht.1)⟩

end
end SPR.N9.Pole44.Chart
