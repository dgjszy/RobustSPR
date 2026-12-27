import SPR.N8.Recovery.Escape
import SPR.N8.Recovery.Order

/-!
# Nine distinct limiting compact coordinates for every run

No assumption on the retained word is needed. We first extract
possibly coincident compact limits, then exclude every collision,
including collisions at either endpoint.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Compact limits along an actual run, before proving separation. -/
structure Track where
  z : Fin 9 → ℝ
  mem : ∀ j, z j ∈ Set.Icc (0 : ℝ) 1
  limit : ∀ j, Tendsto (fun n ↦ u.compact n j) atTop (𝓝 (z j))

theorem select_track :
    ∃ φ : ℕ → ℕ, ∃ h : StrictMono φ, Nonempty (u.subrun h).Track := by
  obtain ⟨φ,h,z,hz⟩ := u.select_compact
  exact ⟨φ,h,⟨⟨z,fun i ↦ (hz i).1,fun i ↦ (hz i).2⟩⟩⟩

namespace Track

variable {u} (g : u.Track)

/-- Physical coordinate, used only at finite nodes. -/
def x (j : Fin 9) := g.z j / (1 - g.z j)

theorem mono : Monotone g.z :=
  fun i j h ↦ le_of_tendsto_of_tendsto (g.limit i) (g.limit j)
    (Eventually.of_forall fun n ↦ (u.compact_mono n).monotone h)

theorem finite {j : Fin 9} (hj : j ≠ 8) : g.z j < 1 := by
  have hl : j ≤ 7 := by omega
  apply (g.mono hl).trans_lt
  refine (g.mem 7).2.lt_of_ne fun he ↦ ?_
  have h := g.limit 7
  rw [he] at h
  exact u.no_penultimate h

theorem physical {j : Fin 9} (hj : g.z j < 1) :
    Tendsto (fun n ↦ u.point n j) atTop (𝓝 (g.x j)) :=
  u.physical_of_lt hj (g.limit j)

/-- Strict order is a conclusion of the sign equations, including
when the last node is at infinity. -/
theorem strict : StrictMono g.z := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  refine (g.mono Fin.castSucc_lt_succ.le).lt_of_ne fun he ↦ ?_
  have hi := g.finite (show i.castSucc ≠ 8 by fin_cases i <;> decide)
  have hj := he ▸ hi
  have hm := g.physical hi
  have hn := g.physical (show g.z i.succ < 1 from hj)
  have h : g.x i.castSucc = g.x i.succ := by rw [x,x,he]
  rw [h] at hm
  have h₀ := u.coincident hm hn
  have hsign := mul_pos (u.slope_sign hm) (u.slope_sign hn)
  have heq : (-1 : ℝ)^(8-i.castSucc.val) * (-1)^(8-i.succ.val) = -1 := by
    fin_cases i <;> norm_num
  rw [mul_mul_mul_comm,heq,neg_one_mul] at hsign
  exact h₀.not_gt (neg_pos.mp hsign)

theorem inverse {j : Fin 9} (hj : g.z j < 1) : g.x j / (1 + g.x j) = g.z j := by
  have h := (sub_pos.mpr hj).ne'
  unfold x
  rw [show 1 + g.z j / (1 - g.z j) = 1 / (1 - g.z j) by field_simp; ring]
  field_simp

theorem first_of_zero {j : Fin 9} (hj : g.z j < 1) (hz : g.x j = 0) : j = 0 := by
  have he := (g.inverse hj).symm
  rw [hz,zero_div] at he
  exact g.strict.injective (he.trans ((g.mem 0).1.antisymm
    ((g.mono (Fin.zero_le j)).trans_eq he)))

end Track
end
end SPR.N8.Shift.Run
