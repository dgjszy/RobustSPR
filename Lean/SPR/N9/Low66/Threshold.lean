import SPR.N9.Low66.Tangent

/-!
# The first pole budget under the shared sign test
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

def testSign (G : Gaps) := threshold G < 0

theorem smallBudget {q : ℝ} (hq : 0 < q) : budget q < 7/40 := by
  rw [budget,div_lt_iff₀ (by positivity)]
  linarith only [sq_nonneg (80*q-33)]

include S

theorem first (h : testSign G) : dt G < J G := by
  unfold testSign threshold at h
  have hp := time_pos G
  have hl {a : ℝ} (ha : 1/4 ≤ t G) (hb : a ≤ 4*t G-1) : a ≤ dt G-J G := by
    unfold dt J
    linarith only [hb,tangent G.qp ha (t1 S)]
  have hs : 10*t G < 7 := by
    by_contra! hh
    linarith only [hl (by linarith only [hh]) (le_refl _),coarse S,hp,h,hh]
  have he := compare_all S (trial (tp G) hs)
  by_contra! hh
  have ha : max 0 (4*t G-1) ≤ dt G-J G := by
    apply max_le (sub_nonneg.mpr hh)
    rcases le_total (1/4) (t G) with ht|ht
    · exact hl ht le_rfl
    linarith only [ht,hh]
  linarith only [h,he,ha]

theorem short (h : testSign G) : t G < budget G.q := by
  have he := first S h
  unfold dt J r at he
  have hq := sub_pos.mpr G.q1
  have hk := sub_pos.mpr (t1 S)
  rw [budget,lt_div_iff₀ (add_pos one_pos G.qp)]
  field_simp at he
  linarith only [he]

theorem small (h : testSign G) : t G < 7/40 := (short S h).trans (smallBudget G.qp)

end
end SPR.N9.Low66
