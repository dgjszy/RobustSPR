import SPR.N9.Pivot.Fifth

/-!
# All three even anchors with the same leading amplitude
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8.Central

namespace Fifth

variable {L : Layout} {S p : ℝ[X]} {K m Z o : ℝ} (h : Fifth L S p K m Z o)
local notation "G" => read p L.N L.n

include h


omit h in
theorem sort (L : Layout) (f : ℝ → ℝ) : f L.r * f L.α = f L.e * f L.p := by
  unfold Layout.e Layout.p
  rcases le_total L.r L.α with a|a
  · rw [max_eq_right a,min_eq_left a,mul_comm]
  rw [max_eq_left a,min_eq_right a]

theorem at_zero :
    mass p L.N L.n * (L.u^2*L.v^2) * L.N = L.e*L.p*L.s*L.i*(L.h*L.k)*L.l := by
  have he := h.high _ (Or.inl rfl)
  rw [evenProduct] at he
  simp only [sub_zero] at he
  have hN := L.dp.trans L.dN
  have hn := hN.trans L.Nn
  have hs := sort L id
  change L.r * L.α = L.e * L.p at hs
  rw [← hs,mass]
  field_simp
  linarith only [he]

theorem mass_bound : bill L ≤ mass p L.N L.n := by
  have h₁ := L.ep
  have h₂ := L.pp
  have h₃ := L.sp
  have h₄ := L.up.trans L.ui
  have h₅ := L.dp
  have hN := h₅.trans L.dN
  have hh := L.dx.trans (L.xy.trans L.yh)
  have hk := L.dx.trans L.xk
  unfold bill Layout.deposit
  rw [div_le_iff₀ (mul_pos (pow_pos L.up 2) (pow_pos L.vp 2))]
  apply le_of_mul_le_mul_right _ hN
  rw [h.at_zero,sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul hh.le hk.le h₅.le (h₅.trans hh).le) (by positivity))
      L.Nl hN.le (by have := h₅.trans hh; have := h₅.trans hk; positivity)

theorem anchor {t : ℝ} (ht : 0 < t) (hn : t ≠ L.n) (hN : t ≠ L.N)
    (ha : t = L.d ∨ t = Z) :
    t * G t * ((t-L.u)^2*(t-L.v)^2) * (t-L.N) =
      (t-L.e)*(t-L.p)*(t-L.s)*(t-L.i)*((t-L.h)*(t-L.k))*(t-L.l) := by
  have he := h.high t (Or.inr ha)
  rw [evenProduct,← neg_sub t L.r,← neg_sub t L.s,← neg_sub t L.h,
    ← neg_sub t L.l,← neg_sub t L.α,← neg_sub t L.i,← neg_sub t L.k,
    ← neg_sub t L.n,← neg_sub t L.u,← neg_sub t L.v] at he
  simp only [neg_mul,mul_neg,neg_neg,neg_sq] at he
  have hs := sort L (fun x ↦ t-x)
  rw [← hs,read,← neg_sub t L.N,← neg_sub t L.n,mul_neg,mul_neg,neg_mul,neg_neg]
  have hv := sub_ne_zero.mpr hn
  have hu := sub_ne_zero.mpr hN
  field_simp
  generalize t-L.r = c,t-L.α = d,t-L.s = e,t-L.h = f,t-L.k = j,t-L.l = a,
    t-L.i = b,t-L.u = u,t-L.v = v,t-L.n = n at he ⊢
  linarith only [he]

theorem center_bound (hl : L.N < L.l)
    (hs : (L.d - L.u) * (L.d - L.v) ≤ (L.h - L.d) * (L.k - L.d)) :
    value L < L.d * G L.d := by
  have h₁ := sub_pos.mpr L.ud
  have h₂ := sub_pos.mpr L.vd
  have h₃ := sub_pos.mpr L.dN
  have h₄ := sub_pos.mpr (L.dx.trans (L.xy.trans L.yh))
  have h₅ := sub_pos.mpr (L.dx.trans L.xk)
  have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr L.ed)
    (sub_pos.mpr (L.pe.trans_lt L.ed))) (sub_pos.mpr L.sd)) (sub_pos.mpr (L.iv.trans L.vd))
  have he := h.anchor L.dp (L.dN.trans L.Nn).ne L.dN.ne (Or.inl rfl)
  rw [← neg_sub L.N L.d,← neg_sub L.h L.d,← neg_sub L.k L.d,← neg_sub L.l L.d] at he
  simp only [neg_mul,mul_neg,neg_neg,neg_inj] at he
  apply lt_of_mul_lt_mul_right _ h₃.le
  have ht := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_left hs hp.le) (sub_lt_sub_right hl L.d)
      h₃.le (mul_pos hp (mul_pos h₄ h₅))
  apply lt_of_mul_lt_mul_right _ (mul_pos (sq_pos_of_pos h₁) (sq_pos_of_pos h₂)).le
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq ht ?_)
  · unfold value Layout.part
    field_simp
  rw [← he]
  ring

end Fifth

end
end SPR.N9.Pivot

