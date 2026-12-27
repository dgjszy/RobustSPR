import SPR.N9.FreeRate.Debit

/-!
# Two quartic roots measured from a common pivot

The last two upper roots have coordinates k,n. The last two lower
roots have coordinates k−K,N. The data retain the real leading ratio.
-/

noncomputable section
namespace SPR.N9.FreeRate

/-- Both charges use the same ordinary width. -/
structure Pair where
  k : ℝ
  n : ℝ
  K : ℝ
  s : ℝ
  τ : ℝ
  r : ℝ
  q : ℝ
  θ : ℝ
  N : ℝ
  kp : 0 < k
  kn : k < n
  Kp : 0 < K
  Kk : K < k
  sp : 0 ≤ s
  st : s < τ
  rp : 0 < r
  rK : r < K
  qp : 0 < q
  top : θ ≤ 1
  bottom : n + r ≤ θ * N
  space_pay : space (k + s) (n + s) K (τ - s) ≤ r
  product_pay : q ≤ K * (k + s) * (n + s) * (n - k + K) / den (k + s) (n + s) K (τ - s)
  second : K * (k + s) ≤ (n + s + K) * r + q
  early : K - r ≤ τ - s
  sum : 4 * q ≤ (τ - s - (K - r))^2

namespace Pair
variable (B : Pair)

def charge (t : ℝ) := (B.K - B.r + B.q / (t + B.τ)) / (t + B.s)
def rate (t : ℝ) := B.θ * B.N / (1 + B.charge t)

theorem tp : 0 < B.τ := B.sp.trans_lt B.st
theorem np : 0 < B.n := B.kp.trans B.kn
theorem rate_pos {t : ℝ} (ht : 0 < t) : 0 < B.rate t := by
  have ha := B.tp
  have hb := B.sp
  have hc := sub_pos.mpr B.rK
  have hd := B.qp
  exact div_pos ((add_pos B.np B.rp).trans_le B.bottom) (by unfold charge; positivity)

theorem debit_actual {t : ℝ} (ht : 0 < t) :
    B.charge t ≤ debit B.k B.n B.K B.τ t := by
  have h := B.sp
  have hp := B.tp
  refine le_trans ?_ (debit_shift B.kp B.kn B.Kp hp.le ht h)
  rw [debit_form (by have := B.kp; positivity) (add_lt_add_left B.kn _)
    B.Kp (sub_nonneg.mpr B.st.le) (by positivity),show t + B.s + (B.τ - B.s) = t + B.τ by ring,
    show B.n + B.s - (B.k + B.s) = B.n - B.k by ring]
  exact div_le_div_of_nonneg_right (add_le_add (sub_le_sub_left B.space_pay _)
    (div_le_div_of_nonneg_right B.product_pay (by positivity))) (by positivity)

theorem space_actual : space B.k B.n B.K B.τ ≤ B.r :=
  (space_shift B.kp B.kn B.Kp B.tp.le B.sp).trans B.space_pay

end Pair

end SPR.N9.FreeRate
end
