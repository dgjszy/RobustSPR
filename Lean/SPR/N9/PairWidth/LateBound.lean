import SPR.N9.PairWidth.Prefix

/-!
# Paying the entire odd quartic after the penultimate root
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

theorem remote_rate {n N γ i z s : ℝ}
    (hi : 0 < i) (hg : i < γ) (hn : γ < n) (hz : n < z)
    (hN : γ < N) (h : s*n < N) :
    N-z+s*(z-n) < (N-γ)/(γ-i)*(z-i) := by
  have hp := hi.trans hg
  have hn' := hp.trans hn
  have hz' := hn'.trans hz
  calc
    _ < (N-n)*z/n := by
      rw [lt_div_iff₀ hn']
      linarith only [mul_lt_mul_of_pos_right h (sub_pos.mpr hz)]
    _ < (N-γ)*z/γ := by
      rw [div_lt_div_iff₀ hn' hp]
      linarith only [mul_pos (mul_pos (hp.trans hN) hz') (sub_pos.mpr hn)]
    _ < _ := by
      rw [div_mul_eq_mul_div,div_lt_div_iff₀ hp (sub_pos.mpr hg)]
      linarith only [mul_pos (mul_pos (sub_pos.mpr hN) hi)
        (sub_pos.mpr (hn.trans hz))]

theorem late_bound {P : Stage} {D : ℝ[X]} {u v w ξ K s n : ℝ} (h : PositiveCoeffs D)
    (hu : 0 < u) (hv : u < v) (hw : v < w) (hy : w < P.Y) (hd : 0 < D.eval u)
    (hi : 0 < P.i) (hn : P.γ < n) (hp : n < P.p)
    (hξ : ξ < P.p) (hk : K < P.p) (hs : 0 < s)
    (eq : ∀ x, D.eval x = cubic 0 ξ K x*(P.N-x)+s*cubic u v w x*(x-n))
    {z : ℝ} (hz : P.p ≤ z) :
    D.eval z < P.G.a/P.G.d*(z-P.i)*cubic 0 ξ K z := by
  have h₁ := P.iY.trans P.Yγ
  have h₂ := P.γp.trans P.pN
  obtain ⟨hc,hg⟩ := prefix_bound h hu hv hw (hy.trans (P.Yγ.trans h₂)) hd eq
  have pt : 0 < z := (hi.trans P.ip).trans_le hz
  have hx : 0 < cubic 0 ξ K z := mul_pos (mul_pos (sub_pos.mpr pt)
    (sub_pos.mpr (hξ.trans_le hz))) (sub_pos.mpr (hk.trans_le hz))
  have he := hp.trans_le hz
  rw [eq,P.ae,P.de]
  refine lt_trans ?_ (mul_lt_mul_of_pos_right (remote_rate hi h₁ hn he h₂ hc) hx)
  have ht := hg z ((hy.trans P.Yp).le.trans hz)
  linarith only [mul_lt_mul_of_pos_left ht (mul_pos hs (sub_pos.mpr he))]

end
end SPR.N9.PairWidth
