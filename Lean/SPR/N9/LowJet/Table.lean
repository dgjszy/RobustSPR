import SPR.N9.LowJet.Form

/-!
# Eight closed-cell polynomial comparisons
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


set_option maxRecDepth 90000

theorem check000 : verify false false 0 = true := by decide +kernel

theorem check001 : verify false false 1 = true := by decide +kernel

theorem check010 : verify false true 0 = true := by decide +kernel

theorem check011 : verify false true 1 = true := by decide +kernel

theorem check100 : verify true false 0 = true := by decide +kernel

theorem check101 : verify true false 1 = true := by decide +kernel

theorem check110 : verify true true 0 = true := by decide +kernel

theorem check111 : verify true true 1 = true := by decide +kernel

theorem table {u v : Bool} {r : ℕ} (h : r = 0 ∨ r = 1) : verify u v r = true := by
  cases u <;> cases v <;> rcases h with rfl|rfl
  · exact check000
  · exact check001
  · exact check010
  · exact check011
  · exact check100
  · exact check101
  · exact check110
  · exact check111
end
end SPR.N9.LowJet
