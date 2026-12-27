import SPR.N9.Narrow.Closed
import SPR.N9.Narrow.Table

/-!
# Positive prices throughout both closed parameter cubes
-/

namespace SPR.N9.Narrow

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone SplitGain.Cap

namespace Price

def coords (B V r w h y : ℝ) : ℕ → ℝ
  | 0 => B
  | 1 => V
  | 2 => r
  | 3 => w
  | 4 => h
  | 5 => y
  | _ => 0

theorem ok {s j k : ℕ}
    (ha : (s = 0 ∧ j = 3 ∧ 1 ≤ k ∧ k ≤ 4) ∨ (s = 1 ∧ j = 1 ∧ 2 ≤ k ∧ k ≤ 6)) :
    ∃ d, test s j k (k + j - 2) d = true := by
  rcases ha with ⟨rfl,rfl,hk,hk'⟩|⟨rfl,rfl,hk,hk'⟩
  · interval_cases k
    · exact ⟨4,first⟩
    · exact ⟨1,test02⟩
    · exact ⟨0,test03⟩
    · exact ⟨0,test04⟩
  interval_cases k
  · exact ⟨0,test12⟩
  · exact ⟨0,test13⟩
  · exact ⟨0,test14⟩
  · exact ⟨0,test15⟩
  · exact ⟨0,test16⟩

set_option maxHeartbeats 1000000 in
theorem certified {s j k : ℕ} {B V r w h y : ℝ}
    (ha : (s = 0 ∧ j = 3 ∧ 1 ≤ k ∧ k ≤ 4) ∨ (s = 1 ∧ j = 1 ∧ 2 ≤ k ∧ k ≤ 6))
    (hB : B ∈ Set.Icc (0 : ℝ) 1) (hV : V ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ price s j k (k + j - 2) B V r w h y := by
  obtain ⟨d,hd⟩ := ok ha
  have hm (i : ℕ) : coords B V r w h y i ∈ Set.Icc (0 : ℝ) 1 := by
    match i with
    | 0 => exact hB
    | 1 => exact hV
    | 2 => exact hr
    | 3 => exact hw
    | 4 => exact hh
    | 5 => exact hy
    | _ + 6 => exact ⟨le_rfl,zero_le_one⟩
  exact cube_sound (d := d) (e := expr s j k (k + j - 2)) hd (coords B V r w h y)
    (fun i => (hm i).1) (fun i _ => (hm i).2)

end Price

end
end SPR.N9.Narrow

