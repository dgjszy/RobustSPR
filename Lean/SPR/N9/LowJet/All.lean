import SPR.N9.LowJet.Interpolate
import SPR.N9.LowJet.Sign

/-!
# The four closed boxes exhaust all ratios
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


theorem row_cover {l a : ℝ} (hl : Unit l) (ha : Unit a) :
    ∃ s : Row, ∃ y r, 0 < s.n ∧ s.test = true ∧ s.Fits l a y r := by
  obtain ⟨hl,hL⟩ := hl
  obtain ⟨ha,hA⟩ := ha
  by_cases h : a ≤ 4 / 5
  · refine ⟨row₀,l,5 * a / 4,by decide,test₀,?_⟩
    constructor <;> norm_num [row₀,Unit] <;> (try constructor) <;> linarith
  by_cases g : 7 / 8 ≤ a
  · refine ⟨row₃,l,8 * a - 7,by decide,test₃,?_⟩
    constructor <;> norm_num [row₃,Unit] <;> (try constructor) <;> linarith
  rcases le_total l (1/2) with k|k
  · refine ⟨row₁,2 * l,(40 * a - 32) / 3,by decide,test₁,?_⟩
    constructor <;> norm_num [row₁,Unit] <;> (try constructor) <;> linarith
  refine ⟨row₂,2 * l - 1,(40 * a - 32) / 3,by decide,test₂,?_⟩
  constructor <;> norm_num [row₂,Unit] <;> (try constructor) <;> linarith

theorem support {h l w a : ℝ} (hh : Unit (2 * h)) (hl : Unit l) (hw : Unit w) (ha : Unit a) :
    ∃ (n : ℕ) (e d : ℝ), 0 < n ∧ 0 ≤ e ∧ 0 ≤ d ∧ 0 ≤ form n h l w a e d := by
  obtain ⟨s,y,r,hn,hs,hf⟩ := row_cover hl ha
  exact ⟨s.n,s.e.read y w r,s.d.read y w r,hn,s.e.nonneg hf.yu hw hf.ru,
    s.d.nonneg hf.yu hw hf.ru,Row.evaluate hs hf hh hw⟩
end
end SPR.N9.LowJet
