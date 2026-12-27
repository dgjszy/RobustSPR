import SPR.N9.Twin.Open

/-!
# Select the second endpoint with the same product of odds
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost

theorem mate (S : Segment) {b : ℝ} (hx : S.x < b) (hy : b < S.y) :
    ∃ t, S.x < t ∧ t < S.y ∧ odds S.x * odds S.y = odds b * odds t := by
  have hb := hy.trans S.y1
  have hp : 0 < odds b := div_pos (S.xp.trans hx) (sub_pos.mpr hb)
  have hu : 0 < odds S.x := div_pos S.xp (sub_pos.mpr S.x1)
  have hv : 0 < odds S.y := div_pos S.yp (sub_pos.mpr S.y1)
  let a := odds S.x * odds S.y / odds b
  have ha : 0 < a := div_pos (mul_pos hu hv) hp
  have hk := add_pos one_pos ha
  have h₁ : odds S.x < a := (lt_div_iff₀ hp).mpr
    (mul_lt_mul_of_pos_left (odds_strict hy S.y1) hu)
  have h₂ : a < odds S.y := (div_lt_iff₀ hp).mpr (by
    rw [mul_comm (odds S.y)]
    exact mul_lt_mul_of_pos_right (odds_strict hx hb) hv)
  refine ⟨a / (1 + a),?_,?_,?_⟩
  · rw [odds,div_lt_iff₀ (sub_pos.mpr S.x1)] at h₁
    rw [lt_div_iff₀ hk]
    linarith only [h₁]
  · rw [odds,lt_div_iff₀ (sub_pos.mpr S.y1)] at h₂
    rw [div_lt_iff₀ hk]
    linarith only [h₂]
  have he : odds (a / (1 + a)) = a := by
    rw [odds,show 1 - a / (1 + a) = 1 / (1 + a) by field_simp; ring]
    field_simp
  rw [he]
  exact (mul_div_cancel₀ _ hp.ne').symm

/-- Either direction of the final comparison is possible. No coincident marks
need be substituted into the original denominators. -/
theorem central {P : Panel} (h : Rise P) :
    ∃ T, Joint P T ∧ (T.x = P.B ∨ T.y = P.B) := by
  obtain ⟨S,hs,hx,hy,he⟩ := (joint h).separate P.gb P.bf
  obtain ⟨t,hu,hv,ht⟩ := mate S hx hy
  rcases lt_trichotomy P.B t with hl|hl|hl
  · let T : Segment := ⟨P.B,t,P.bp,hl,hv.trans S.y1⟩
    exact ⟨T,hs.shrink ⟨hx.le,hv.le,ht⟩,.inl rfl⟩
  · rw [← hl] at ht
    exact (he ht).elim
  let T : Segment := ⟨t,P.B,S.xp.trans hu,hl,P.b1⟩
  rw [mul_comm (odds P.B)] at ht
  exact ⟨T,hs.shrink ⟨hu.le,hy.le,ht⟩,.inr rfl⟩

end
end SPR.N9.Twin
