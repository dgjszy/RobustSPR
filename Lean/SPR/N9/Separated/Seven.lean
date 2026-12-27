import SPR.N9.Separated.Transport

/-!
# Ordering the seven separating frequencies

The junction lies between the third low cut and the first high cut.
All three ranges are evaluated at a common positive s.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

open General.Split

def seven (x y : Triple) (s : ℝ) : Fin 7 → ℝ :=
  ![x 0,x 1,x 2,1 / s,y 0 / s^2,y 1 / s^2,y 2 / s^2]

variable {x y : Triple} {L H : RawBox 5}

theorem order (hx : Cuts L x) (hy : Cuts H y) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < s → StrictMono (seven x y s) ∧ ∀ i, 0 < seven x y s i := by
  have ha := one_div_pos.mpr (hx.pos 2)
  filter_upwards [gt_mem_nhds ha, gt_mem_nhds (hy.pos 0)] with s h₁ h₂
  intro hs
  have h₃ : x 2 < 1 / s := by
    rw [lt_div_iff₀ hs, mul_comm]
    exact (lt_div_iff₀ (hx.pos 2)).mp h₁
  have h₄ : 1 / s < y 0 / s^2 := by
    rw [div_lt_div_iff₀ hs (sq_pos_of_pos hs)]
    linarith only [mul_lt_mul_of_pos_right (show s < y 0 from h₂) hs]
  have hm : StrictMono (seven x y s) := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro i
    fin_cases i
    · exact hx.mono (show (0 : Fin 3) < 1 by decide)
    · exact hx.mono (show (1 : Fin 3) < 2 by decide)
    · exact h₃
    · exact h₄
    · exact div_lt_div_of_pos_right (hy.mono (show (0 : Fin 3) < 1 by decide)) (sq_pos_of_pos hs)
    · exact div_lt_div_of_pos_right (hy.mono (show (1 : Fin 3) < 2 by decide)) (sq_pos_of_pos hs)
  exact ⟨hm,fun i ↦ lt_of_lt_of_le (show 0 < seven x y s 0 from hx.pos 0)
    (hm.monotone (Fin.zero_le i))⟩

theorem seven_sign {s : ℝ} {v : Vec} (p : Fin 2)
    (h₁ : ∀ i : Fin 3, 0 < sign p.val i.val * component p v (x i))
    (h₂ : 0 < component p v (1 / s))
    (h₃ : ∀ i : Fin 3, 0 < sign p.val i.val * component p v (y i / s^2))
    (i : Fin 7) : 0 < sign p.val i.val * component p v (seven x y s i) := by
  fin_cases i
  · exact h₁ 0
  · exact h₁ 1
  · exact h₁ 2
  · have he : sign (R := ℝ) p.val 3 = 1 := by fin_cases p <;> norm_num [sign]
    change 0 < sign (R := ℝ) p.val 3 * component p v (1 / s)
    rwa [he,one_mul]
  · change 0 < sign p.val 4 * component p v (y 0 / s^2)
    rw [show sign (R := ℝ) p.val 4 = sign p.val 0 by fin_cases p <;> norm_num [sign]]
    exact h₃ 0
  · change 0 < sign p.val 5 * component p v (y 1 / s^2)
    rw [show sign (R := ℝ) p.val 5 = sign p.val 1 by fin_cases p <;> norm_num [sign]]
    exact h₃ 1
  · change 0 < sign p.val 6 * component p v (y 2 / s^2)
    rw [show sign (R := ℝ) p.val 6 = sign p.val 2 by fin_cases p <;> norm_num [sign]]
    exact h₃ 2

end
end SPR.N9.Separated
