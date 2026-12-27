import SPR.N9.FifthBox.Payment

/-!
# Eliminating the upper true root by a common affine bound
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

variable {q z : ℝ} (r : p.Reading q z)
include r


theorem Reading.surplus {v : ℝ} (hv : p.M ≤ v) (ho : p.offer ≤ v) :
    1+p.a*p.h+4/5*(1-p.o)*p.h < p.a*p.K p.o + v*(1-p.a) := by
  have h₁ : p.a*p.K q ≤ p.a*p.K p.o + v*(p.a*(q-p.o)/p.o) := by
    have h : p.a*(16/5*p.l*(q-p.o)) = p.M*(p.a*(q-p.o)/p.o) := by
      have := p.op
      unfold M
      field_simp
    linarith only [h,mul_le_mul_of_nonneg_left (slope_cap r.oq r.qt) p.ap.le,
      mul_le_mul_of_nonneg_right hv (div_pos (mul_pos p.ap (sub_pos.mpr r.oq)) p.op).le]
  have h₂ : 4/5*(1-p.o)*p.h ≤ v*((1-p.o)*z/p.o) := by
    have hh : p.h ≤ 4*p.l*z := by
      apply le_of_mul_le_mul_left _ p.ap
      linarith only [r.limit]
    apply le_trans _ (mul_le_mul_of_nonneg_right hv
      (div_pos (mul_pos (sub_pos.mpr p.ot) r.zp) p.op).le)
    unfold M
    have := p.op
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (sub_pos.mpr p.ot).le]
  linarith only [r.inner,h₁,h₂,mul_le_mul_of_nonneg_right ho r.budget.le,
    mul_lt_mul_of_pos_left r.spend (offer_pos.trans_le ho)]

omit r in
theorem offer_eq :
    p.offer = 1-p.o + p.a*(p.gain-p.cost) := by
  have h := sub_pos.mpr p.aol
  unfold offer gain cost
  rw [div_eq_iff h.ne',add_mul,mul_assoc p.a (_ - _),
    sub_mul _ (_ / _),div_mul_cancel₀ _ h.ne']
  ring

omit r in
theorem initial_eq :
    p.K p.o = p.base + 1-p.o := by
  unfold K rad base
  ring

theorem Reading.valid : p.Valid := by
  refine ⟨r.lower,r.fees.1,r.fees.2,?_⟩
  have hp := p.ap
  rcases le_total p.M p.offer with h|h
  · left
    have hh := r.surplus h le_rfl
    rw [offer_eq,initial_eq] at hh
    unfold J C
    field_simp
    linarith only [hh]
  right
  intro m _ hm
  have hh := r.surplus (show p.M ≤ 1-m by linarith only [hm])
    (by linarith only [h,hm] : p.offer ≤ 1-m)
  rw [initial_eq] at hh
  unfold C
  field_simp
  linarith only [hh]

end Point

end
end SPR.N9.FifthBox
