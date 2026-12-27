import SPR.N8.Triple.Forward
import SPR.N8.Head11.Catalogue

/-!
# The positive catalogue after exclusion of 012334466
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open General View

def test (k : PhaseChart) (c : ℕ × ℕ) (o : Bool) : Bool :=
  let i := Early.position k
  decide (Five.Pattern k c.1 c.2 o true (i 0) (i 1) (i 3) (i 4) (i 5) (i 6)
    (i 7) (i 8) ∧ cell k c.1 c.2 o (i 2) = 2 ∧ source k c.1 c.2 o (i 2) = 3)

def directList := Head11.positive.filter (fun c => !(test .positive c false))

theorem lists : directList = [(2,6),(3,6),(4,6),(4,7),(4,8)] := by decide +kernel

theorem rejected {K : Box 8} (W : Witness K) : test W.chart W.cuts false = false := by
  apply decide_eq_false
  rintro ⟨h,hc,hs⟩
  exact forward (W := W) h hc hs

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ Head11.positive) :
    u.cuts ∈ directList := by
  have he := rejected (u.s 0).witness
  rw [u.chart,u.repeated] at he
  exact List.mem_filter.mpr ⟨hc,by simp [he]⟩

end
end SPR.N8.Triple
