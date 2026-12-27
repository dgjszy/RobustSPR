import SPR.N8.Stack.Carry

/-!
# The same length argument for the early factor alone

Transferring only the two comparisons and the mass bound makes the
slope identity exact.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

variable (hm : A.b < P.R.m)
include hm

theorem value_rise :
    P.g A.a * ((A.u - A.a) * (A.d - A.a)) < P.g A.b * ((A.u - A.b) * (A.d - A.b)) :=
  P.first hm (mul_pos (sub_pos.mpr A.au) (sub_pos.mpr (A.au.trans A.ud))) A.value_rise

theorem slope' {t : ℝ} (ht : A.s ≤ t) (hd : t ≤ A.d) :
    P.g t - P.g A.e ≤ (t - A.e) * (1 - A.p * A.s / (A.u * t)) := by
  have hp := A.sp.trans_le ht
  refine (P.step A.ep (A.es.trans_le ht) hd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr (A.es.trans_le ht)).le
  apply sub_le_sub_left
  refine le_trans ?_ (div_le_div_of_nonneg_right (A.mass_short.trans
    (P.deposit hm)) (mul_pos A.ep hp).le)
  have he := A.ep
  have hu := A.up
  field_simp
  exact le_rfl

theorem upper_b :
    P.g A.b < A.lam * (1 - P.L.p / (A.a * A.b)) := by
  have hab := sub_pos.mpr A.ab
  have ha := sub_pos.mpr A.au
  have hd := sub_pos.mpr (A.au.trans A.ud)
  have h₁ := P.step A.ap A.ab A.bd.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_pos ha hd).le
  rw [Layout.lam,div_mul_eq_mul_div,lt_div_iff₀ A.den_pos]
  apply lt_of_mul_lt_mul_left _ hab.le
  unfold Layout.denom
  generalize 1-A.mass/(A.a*A.b) = q at h₂ ⊢
  linarith only [P.value_rise hm,h₂]

theorem upper : A.d * P.g A.d + A.rate * P.L.p < A.budget := by
  have h₁ := P.step A.bp A.bd le_rfl
  have h₂ := P.upper_b hm
  have ha := A.ap
  have hb := A.bp
  have hd := A.dp
  unfold Layout.rate Layout.budget
  field_simp at h₁ h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_lt_mul_of_pos_left h₂ hd]

/-- The sharp input to the central length argument. -/
theorem anchor : A.d * P.g A.d < A.part A.p A.i := by
  by_contra! hp
  have he : (A.d-A.e)*(A.d-A.p)*((A.d-A.s)/(A.d-A.u)) ≤ A.d*P.g A.d := by
    have h₁ := sub_pos.mpr A.ed
    have h₂ := sub_pos.mpr (A.pe.trans_lt A.ed)
    have h₃ := sub_pos.mpr A.sd
    have h₄ := sub_pos.mpr A.ud
    refine le_trans ?_ hp
    exact le_mul_of_one_le_right (by positivity)
      ((one_le_div (sub_pos.mpr A.vd)).mpr (sub_le_sub_left A.iv.le _))
  have hu := A.up
  have hd := A.dp
  have h₁ := sub_pos.mpr A.ud
  have ht := P.slope' hm A.sd.le le_rfl
  have hb : (A.d-A.e)*((A.u-A.s)/(A.d-A.u))*(1-A.p/A.u) ≤ P.g A.e := by
    field_simp at ht he ⊢
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_right ht h₁.le,mul_le_mul_of_nonneg_right he hu.le]
  have hr : (A.u-A.s)*(1-A.p/A.u) < P.g A.e := by
    refine lt_of_lt_of_le ?_ hb
    apply mul_lt_mul_of_pos_right _ (sub_pos.mpr
      ((div_lt_one hu).mpr (A.pe.trans_lt (A.ea.trans A.au))))
    rw [← mul_div_assoc,lt_div_iff₀ h₁,mul_comm (A.d-A.e)]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (A.ea.trans A.au) _) (sub_pos.mpr A.su)
  have hi : A.s-A.b < A.a-A.e := by
    by_contra! hh
    have hs := P.slope' hm le_rfl A.sd.le
    rw [mul_div_mul_right _ _ A.sp.ne'] at hs
    linarith only [P.odd_order hm hh,mul_lt_mul_of_pos_right hr (sub_pos.mpr A.es),
      mul_le_mul_of_nonneg_right hs (sub_pos.mpr A.su).le]
  exact (not_lt.mpr (A.lower hi.le)) ((add_le_add hp
    (mul_le_mul_of_nonneg_left (A.mass_lower.trans (P.deposit hm)) A.rate_pos.le)).trans_lt
    (P.upper hm))

end Slice

end
end SPR.N8.Stack
