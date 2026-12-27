import SPR.N9.Crest.Intercept

/-!
# Two actual contacts allow the provisional parameter z to be zero
-/
namespace SPR.N9.Crest
noncomputable section

namespace Source
variable (P : Source)

/-- The estimated positions are used only after both tests have been supplied. -/
structure Tests : Prop where
  pc : P.p < P.c
  zc : P.z < P.c
  early : ∃ u, P.p < u ∧ u < P.q ∧
    P.G * (P.q - P.p) * (1 - P.z / P.p) < (P.c - P.p) * P.M u
  late : ∃ v, P.c < v ∧ v < P.q ∧
    (v - P.z) * (v - P.p) < (v - P.c) * (v + P.b) * P.M v

namespace Tests
variable {P} (g : P.Tests) (t : Bool)
include g

theorem upper :
    (P.c - P.p) * (P.q + P.L t) < (P.q - P.p) * (P.z + P.L t) := by
  obtain ⟨v,hc,hq,h⟩ := g.late
  have hv := P.cp.trans hc
  rw [mul_assoc (v - P.c)] at h
  have he := h.trans (mul_lt_mul_of_pos_left (P.at_rate t hv hq) (sub_pos.mpr hc))
  have hg : (P.c - P.p) * (v + P.L t) < (v - P.p) * (P.z + P.L t) := by
    linarith only [he]
  apply lt_of_mul_lt_mul_right _ (add_pos hv (P.Lp t)).le
  linarith only [mul_lt_mul_of_pos_right hg (add_pos P.qp (P.Lp t)),
    mul_pos (mul_pos (sub_pos.mpr hq) (add_pos P.pp (P.Lp t)))
      (add_pos_of_nonneg_of_pos P.zz (P.Lp t))]

theorem lower :
    P.G * (P.q - P.p) * (1 - P.z / P.p) * (P.p + P.b) <
      (P.c - P.p) * (P.p + P.L t) := by
  obtain ⟨u,hp,hq,h⟩ := g.early
  have hu := P.pp.trans hp
  have ht : P.M u * (P.p + P.b) < P.p + P.L t := by
    apply lt_of_mul_lt_mul_right _ (add_pos hu P.bp).le
    linarith only [mul_lt_mul_of_pos_right (P.at_rate t hu hq) (add_pos P.pp P.bp),
      mul_pos (sub_pos.mpr (P.bL t)) (sub_pos.mpr hp)]
  refine (mul_lt_mul_of_pos_right h (add_pos P.pp P.bp)).trans ?_
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left ht (sub_pos.mpr g.pc)

theorem clear :
    P.K t * (P.p - P.z) < (P.z + P.L t) * P.p * P.I * P.A t := by
  have hh := mul_lt_mul_of_pos_right (g.upper t) (add_pos P.pp (P.Lp t))
  have hg := mul_lt_mul_of_pos_right (g.lower t) (add_pos P.qp (P.Lp t))
  rw [G,one_sub_div P.pp.ne',div_mul_eq_mul_div,div_mul_div_comm,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (mul_pos P.Ip P.pp)] at hg
  rw [K,← P.eq_V t,← P.eq_A t]
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr P.pq).le
  have h := mul_lt_mul_of_pos_right hh (mul_pos P.Ip P.pp)
  linarith only [mul_lt_mul_of_pos_right hg (P.dp t),mul_lt_mul_of_pos_right h (P.dp t)]

theorem low : P.lowZ t < P.z := by
  rw [lowZ,div_lt_iff₀ (mul_pos (P.dp t) (P.Fp t)),P.eq_Z,F]
  have hh := mul_lt_mul_of_pos_right (g.clear t) (P.dp t)
  rw [← P.L_eq t]
  linarith only [hh]
end Tests

end Source
end
end SPR.N9.Crest
