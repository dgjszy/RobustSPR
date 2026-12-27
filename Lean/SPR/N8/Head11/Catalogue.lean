import SPR.N8.Head11.Actual
import SPR.N8.Tail56.Catalogue

/-!
# Removal of 011334466 from the recurrent positive list
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General View

def test (k : PhaseChart) (c : ℕ × ℕ) : Bool :=
  let i := Early.position k
  decide (Five.Pattern k c.1 c.2 false true (i 0) (i 1) (i 3) (i 4) (i 5) (i 6)
    (i 7) (i 8) ∧ i 1 < i 2 ∧ cell k c.1 c.2 false (i 2) = 1 ∧
    source k c.1 c.2 false (i 2) = 2)

def positive := Five.positive.filter (fun c => !(test .positive c))

theorem lists : positive = [(2,6),(2,7),(3,6),(4,6),(4,7),(4,8)] := by decide +kernel

theorem rejected {K : Box 8} (W : Witness K) : test W.chart W.cuts = false := by
  apply decide_eq_false
  rintro ⟨h,ha,hb,hc⟩
  exact impossible (W := W) h ha hb hc

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ Five.positive) :
    u.cuts ∈ positive := by
  have he := rejected (u.s 0).witness
  rw [u.chart,u.repeated] at he
  exact List.mem_filter.mpr ⟨hc,by simp [he]⟩

end
end SPR.N8.Head11
