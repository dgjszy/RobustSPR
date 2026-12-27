import SPR.N9.FreeDomain.Case

/-!
# The price is strictly above the crossing threshold
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open FreeTable FreeDomain
variable {T : ℝ} {q : Zone}

theorem enough_price (h : V.Enough) (ht : V.m ≤ T) :
    V.b * (1 - V.ζ) ≤ V.partX T := by
  have h' : V.b * V.δ ≤ (V.Ω - 1) * V.f T := by
    apply le_of_mul_le_mul_left _ V.width_pos
    rw [← mul_assoc,← V.bz,← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (V.f_mono ht)
      (mul_pos V.width_pos (sub_pos.mpr V.Ω1)).le)
  rw [show 1 - V.ζ = V.δ / V.Ω by
    unfold ζ
    rw [sub_div,div_self V.Ωp.ne']
    ring]
  rw [partX,← mul_div_assoc,mul_comm (V.f T)]
  exact div_le_div_of_nonneg_right h' V.Ωp.le

theorem full_price (h : V.Region q) (ht : V.m ≤ T) (hf : q.full) :
    V.b ≤ V.price q T := by
  have hp : V.price q T = V.partX T + V.b * V.ζ := by rw [price,Zone.load,if_pos hf]; rfl
  rw [hp]
  linarith only [V.enough_price (h.large hf) ht]

theorem small_cap {x : ℝ} (ht : V.m ≤ T) (hh : x * V.Ω ≤ 2 / 3 * (V.Ω - 1)) :
    x < V.partX T := by
  rw [partX,lt_div_iff₀ V.Ωp]
  exact hh.trans_lt (mul_lt_mul_of_pos_right (V.f_min ht) (sub_pos.mpr V.Ω1))

theorem crosses (h : V.Region q) (ht : V.m ≤ T) : V.b * V.a < V.price q T := by
  have hi := mul_lt_of_lt_one_right V.ap V.b1
  have hi' := mul_lt_of_lt_one_right V.bp V.a1
  have hd := h.band
  cases q with
  | small => exact hi'.trans_le (V.full_price h ht rfl)
  | large => exact hi'.trans_le (V.full_price h ht rfl)
  | short =>
    obtain ⟨hl,_,ha⟩ := hd
    change V.b * V.a < V.partX T
    rw [mul_comm]
    refine (hi.trans ha).trans (V.small_cap ht ?_)
    unfold width at hl
    linarith only [hl,V.δΩ]
  | middle =>
    change V.b * V.a < V.partX T + V.b * V.ζ / 2
    rw [mul_comm]
    have hr : 6 / 5 ≤ V.width ∧ V.a < 1 / 3 := by
      rcases hd with ⟨hl,_,ha⟩ | ⟨hl,_,ha⟩ <;> constructor <;> linarith
    apply lt_add_of_lt_of_nonneg _ (div_nonneg (mul_pos V.bp V.ζp).le (by norm_num))
    refine (hi.trans hr.2).trans (V.small_cap ht ?_)
    have hl := hr.1
    unfold width at hl
    linarith only [hl,V.δΩ]


end SPR.N9.FreeRate.View
end
