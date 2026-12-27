import SPR.N9.SingleLate.MiddleGap

/-!
# Bound the discount at the auxiliary point

The same n can replace N and κ in the two positive fractions.
The true contact bounds are needed only when the test point is before i.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {t : Layout} {v : State} {f : Early} {y : ℕ}

def baseD (f : Early) (y : ℕ) := divD f.n (compU y f.n)
def boostD (f : Early) (y : ℕ) :=
  mulD (baseD f y) (2 * scale + mulD (y - scale) (baseD f y))
def rateU (v : State) (f : Early) (y : ℕ) :=
  divU (y + scale - v.e - mulD v.d (boostD f y)) y

theorem boost_le (h : First f t) (hs : t.s < val y) (hi : val y < t.i) :
    val (boostD f y) ≤ t.boost (val y) := by
  have hp := t.sp.trans hs
  have ht := t.ws.trans hs
  have hn := h.n.trans t.nk.le
  have hk := t.kX.trans t.XI
  have h₁ : val (baseD f y) ≤ t.κ / (1 - val y * t.κ) :=
    ratio_lower hn (diff_upper unit.ge (prod_lower le_rfl hn)) (gap_pos hp hi hk.le)
  have h₂ : val (baseD f y) ≤ t.N / (1 - val y * t.N) :=
    ratio_lower h.n (diff_upper unit.ge (prod_lower le_rfl h.n))
      (gap_pos hp hi (t.nk.trans hk).le)
  have he := prod_lower (diff_lower (le_refl (val y)) unit.ge ht.le) h₁
  have hh := mul_le_mul h₂ (add_le_add (le_refl (1:ℝ)) he)
    (add_nonneg zero_le_one (nn _)) ((nn _).trans h₂)
  have hf := mul_lower (baseD f y) (2 * scale + mulD (y - scale) (baseD f y))
  rw [sum,twice,unit,mul_one] at hf
  unfold boostD
  unfold Layout.boost
  linarith only [hf,hh,h₁]

theorem recovery_le (a : Fits v t) (h : First f t) (hs : t.s < val y) (hi : val y < t.i) :
    t.recovery (val y) ≤ val (rateU v f y) := by
  have hp := t.sp.trans hs
  have hh := prod_lower (d_le a) (boost_le h hs hi)
  have he := diff_upper (diff_upper (addU (le_refl (val y)) unit.ge) a.e) hh
  refine le_trans ?_ (div_upper _ hp)
  rw [le_div_iff₀ hp,Layout.recovery]
  refine le_trans ?_ he
  field_simp
  linarith only

def denD (v : State) (y k : ℕ) := compD y (mulU v.x (scale - k))
def costU' (v : State) (f : Early) (y k : ℕ) :=
  divU (mulU (rateU v f y) (compU y (v.x + v.extra))) (denD v y k)

theorem cost_le {k : ℕ} (a : Fits v t) (h : First f t) (hh : val k ≤ t.H)
    (hs : t.s < val y) (hi : val y < t.i) (he : 0 < val (denD v y k)) :
    t.recovery (val y) * ((1 - val y * t.D) / (1 - val y * (1 / t.h))) ≤ val (costU' v f y k) := by
  have hp := t.sp.trans hs
  have hf := div_pos (gap_pos hp hi (dI t).le) (gap_pos hp hi (gap_h t).le)
  have hl := mul_le_mul (recovery_le a h hs hi) (gap_le hp hi a.x hh a.extra he) hf.le (nn _)
  refine hl.trans ?_
  rw [← mul_div_assoc]
  exact ratio_upper (mul_upper _ _) le_rfl he

end SPR.N9.SingleLate
end
