import SPR.N9.FreeDomain.Price

/-!
# The simultaneous slope purchase at v and 1
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open FreeTable FreeDomain
variable {T : ℝ} {q : Zone}

theorem floor_eq (t : ℝ) : V.floor t = 1 + V.m * (V.partX t / V.z) := by
  rw [floor,partX,f,z,div_div,mul_comm V.Ω (V.n - 1)]
  ring

theorem slope_ok {x : ℝ} (h : V.ceiling * x ≤ V.partX T + V.z * V.ζ / (V.δ - V.v)) :
    V.ceiling * (1 + V.m * (x / V.z)) ≤ V.floor T := by
  rw [V.floor_eq]
  have hz := V.z_pos
  have hm := V.mp
  have he := mul_le_mul_of_nonneg_left h (div_pos hm hz).le
  unfold ceiling at he ⊢
  rw [← sub_nonneg] at he ⊢
  convert he using 1
  have hd := sub_pos.mpr V.vδ
  field_simp
  ring

theorem price_ok (h : V.Region q) (ht : V.m ≤ T) :
    V.ceiling * (1 + V.m * (V.price q T / V.z)) ≤ V.floor T := by
  apply V.slope_ok
  by_cases hf : q.full
  · have he : V.price q T = V.partX T + V.b * V.ζ := by rw [price,Zone.load,if_pos hf]; rfl
    rw [he]
    have hd := sub_pos.mpr V.vδ
    have h₀ := mul_nonneg (div_pos (mul_pos V.mp V.ζp) hd).le
      (sub_nonneg.mpr (V.enough_price (h.large hf) ht))
    rw [V.bz]
    have hid : V.δ - V.v = V.width + V.m := by unfold width m; ring
    unfold ceiling
    rw [← sub_nonneg]
    convert h₀ using 1
    rw [hid]
    have hw := V.width_pos
    have hm := V.mp
    field_simp
    ring
  have hh : V.partX T ≤ V.price q T ∧ V.price q T ≤ V.partX T + V.z * V.ζ / (V.δ - V.v) := by
    cases q with
    | small => exact False.elim (hf rfl)
    | large => exact False.elim (hf rfl)
    | short => exact ⟨le_rfl,le_add_of_nonneg_right
        (div_pos (mul_pos V.z_pos V.ζp) (sub_pos.mpr V.vδ)).le⟩
    | middle =>
      have h₁ : 1 < V.width := by
        rcases h.band with ⟨hl,_,_⟩ | ⟨hl,_,_⟩ <;> linarith only [hl]
      have h₂ : V.δ - V.v ≤ V.width * 2 := by unfold width at *; linarith only [h₁,V.vp]
      change V.partX T ≤ V.partX T + V.b * V.ζ / 2 ∧ V.partX T + V.b * V.ζ / 2 ≤ _
      refine ⟨le_add_of_nonneg_right (div_nonneg (mul_pos V.bp V.ζp).le (by norm_num)),
        add_le_add le_rfl ?_⟩
      rw [b,div_mul_eq_mul_div,div_div]
      exact div_le_div_of_nonneg_left (mul_pos V.z_pos V.ζp).le (sub_pos.mpr V.vδ) h₂
  exact (mul_le_of_le_one_left ((V.part_pos ht).le.trans hh.1) V.ceiling_lt.le).trans hh.2


end SPR.N9.FreeRate.View
end
