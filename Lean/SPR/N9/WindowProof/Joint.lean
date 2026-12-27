import SPR.N9.WindowProof.Prices

/-!
# Joint low charge and the excess fee

The charge uses arbitrary lower bounds a and p, not a monotonicity
claim about the difference of two square penalties.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}

def Charged (v : Data9) (A : ℕ) : Prop := v.H + val A ≤ v.I + (v.η - v.R)

theorem charge (f : Ready c v) (h : Laws v) (w : Valid s v)
    {a : ℕ} (ha : val a ≤ v.a) : Charged v (joint c s a) := by
  have hp : 0 < v.I + (v.η - v.R) - v.H := by linarith only [h.high.strong,v.Pp]
  have hc : val (divD (energy c s) (mulU c.X c.X)) ≤ v.C := by
    have ht := prod_upper f.X f.X v.xp.le
    rw [← sq] at ht
    exact (ratio_lower (energy_le f h w) ht (sq_pos_of_pos v.xp)).trans_eq
      (mul_div_cancel_right₀ _ (sq_pos_of_pos v.xp).ne')
  have he := h.high.dual (val a) (val c.p) (nn _) ha (nn _) f.p.le
  have hu := cost_at (mul_upper a c.p) hc
  have ht := ratio_upper (show 2 * PeakReserve.cost (val a * val c.p) v.C ≤
      val (2 * costU (mulU a c.p) (divD (energy c s) (mulU c.X c.X))) by
    rw [twice]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)) f.h
      (zero_lt_one.trans_le f.oneH)
  rw [Charged,← le_sub_iff_add_le']
  refine lower_hi (lower_hi ?_ ?_) (clip hp.le ?_)
  · linarith only [h.high.strong,f.p]
  · linarith only [h.high.reach,ha,v.Rη]
  rw [sum]
  linarith only [he,ht]

theorem budget_le (h : Laws v) {A : ℕ} (e : Charged v A) :
    v.H + val A + (v.η - v.R) * (1 / v.R - 1) ≤ v.F := by
  have ht := h.width.excess
  rw [mul_sub,mul_one_div,mul_one]
  unfold Charged at e
  linarith only [e,ht]

theorem charge_le (h : Laws v) {A : ℕ} (e : Charged v A) : v.H + val A ≤ v.F := by
  have hr := (one_le_div v.Rp).mpr v.Ru.le
  linarith only [budget_le h e,mul_nonneg (sub_pos.mpr v.Rη).le (sub_nonneg.mpr hr)]

theorem gap_le (f : Ready c v) (w : Valid s v) (h : Laws v)
    {A : ℕ} (e : Charged v A) :
    let z := mulD c.x s.b
    val (divD (mulD A z - (scale - mulD c.y s.b)) z) ≤ v.η - v.R := by
  let z := mulD c.x s.b
  have hm : val z ≤ 1 / v.K := inverse f w
  have hy : val (mulD c.y s.b) ≤ v.H / v.K := by
    apply (prod_lower f.y.le w.b).trans_eq
    rw [← v.Hx,mul_assoc,v.xb,mul_one_div]
  have hg : (val A - (v.η - v.R)) * val z + v.H / v.K ≤ 1 := by
    rcases le_total 0 (val A - (v.η - v.R)) with hn|hn
    · refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hm hn) le_rfl) ?_
      rw [mul_one_div,← add_div,div_le_one v.Kp]
      unfold Charged at e
      linarith only [v.IK,e]
    have hx := mul_nonpos_of_nonpos_of_nonneg hn (nn z)
    have ht := (div_le_one v.Kp).mpr (show v.H ≤ v.K by
      linarith only [HR h,v.Rp])
    linarith only [hx,ht]
  apply down (sub_pos.mpr v.Rη).le
  apply clip (mul_nonneg (sub_pos.mpr v.Rη).le (nn z))
  have hd := diff_upper unit.ge hy
  change val (mulD A z) - val (scale - mulD c.y s.b) ≤ (v.η - v.R) * val z
  linarith only [mul_lower A z,hd,hg]

theorem fee_le (f : Ready c v) (w : Valid s v) (h : Laws v)
    {A : ℕ} (e : Charged v A) : val (fee c s A) ≤ v.F := by
  have hm := eta_le f h w
  have hd := lower_hi (gap_le f w h e) (diff_lower hm f.R v.Rη.le)
  have hr := diff_lower (ratio_lower unit.le f.R v.Rp) unit.ge ((one_le_div v.Rp).mpr v.Ru.le)
  exact lower_hi w.F (lower_hi
    ((addL (addL f.H (le_refl (val A))) (prod_lower hd hr)).trans (budget_le h e))
    ((ratio_lower hm f.R v.Rp).trans (etaFee h).le))

end SPR.N9.WindowProof
end
