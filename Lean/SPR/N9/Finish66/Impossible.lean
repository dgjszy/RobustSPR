import SPR.N9.Finish66.Signed

/-!
# Exhaust the sign cases on the actual physical model
-/
namespace SPR.N9.Finish66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
open Short66 (z zY)
open Cap66 (k n₀ n₁ rate cut kp)
open Cross.Cone (N)
variable {G : Gaps} (S : Model G)

theorem false_of_total (s : Sign) (h : (point G).total s ≤ 0) (hs : InBox (point G)) :
    False := (total_pos s hs).not_ge h

include S

theorem impossible : False := by
  have ht := allowed S
  have h₀ := initial S
  have h₁ := next S
  have h (s : Sign) (j : ℕ) {x : ℝ} (hx : x ≤ 0) :=
    mul_nonpos_of_nonneg_of_nonpos (multiplier_nonneg s ht j) hx
  rcases le_or_gt (rate G) 0 with hr|hr
  · have h₂ := at_two S hr
    have h₃ := at_three S hr
    apply false_of_total .low _ ht
    simp only [Box.total]
    linarith only [h .low 0 h₀.1,h .low 1 h₁.1,h .low 2 h₂.1,h .low 3 h₃.1,
      h .low 5 h₀.2,h .low 6 h₁.2,h .low 7 h₂.2,h .low 8 h₃.2,h .low 10 (gate S)]
  rcases le_or_gt (n₁ G) 0 with hn|hn
  · have hh : (point G).a₄ ≤ 0 := by
      rw [four]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) (Power66.up G).le)
          (sub_nonneg.mpr G.h1.le)) hn
    apply false_of_total .zero _ ht
    simp only [Box.total]
    linarith only [h .zero 0 h₀.1,h .zero 1 h₁.1,h .zero 12 hh]
  have h₄ := at_four S hr hn
  apply false_of_total .high _ ht
  simp only [Box.total]
  linarith only [h .high 0 h₀.1,h .high 1 h₁.1,h .high 4 h₄.1,
    h .high 5 h₀.2,h .high 6 h₁.2,h .high 9 h₄.2]

omit S in
/-- Shared eight marked rows, without individual width degree suppression. -/
theorem strip {D : Normal.Data} (C : Quartet.Strip D) (m : Normal.Pin D 6 false) : False := by
  obtain ⟨_,⟨M⟩⟩ := Middle66.necessary C m
  exact impossible M

end
end SPR.N9.Finish66
