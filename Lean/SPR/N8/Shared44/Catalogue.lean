import SPR.N8.Shared44.Actual
import SPR.N8.Shared44.Transfer
import SPR.N8.Shared44.First
import SPR.N8.Shared44.Cubic
import SPR.N8.Scale44.Inputs
import SPR.N8.Price44.Close
import SPR.N8.Triple.Catalogue

/-!
# Exclusion of 011234466 on the direct octic chart
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44 General

theorem charges {G : Geometry} (Q : Shape G) [Q.Tight] (A : Q.Readings) : G.Charges Q.σ :=
  ⟨Q.σp,Q.σ1,Q.first A,Q.second A,Q.sign,Q.cubic A⟩

/-- A genuine witness would supply every input to the five-dimensional cover. -/
theorem exclude {K : Box 8} {W : Witness K}
    {t a b u v x y m p : Fin W.chart.rows}
    (h : Bridge112.Pattern W.chart W.left W.right true t a b u v x y m p) : False := by
  have R : W.Regular := ⟨h.1.1,h.1.2.1⟩
  obtain ⟨N⟩ := Lower44.normal R h.2
  let B := basis R h N (at_second R h N)
  haveI : B.Q.Tight := B.tight (Lower44.sharp R h.2 N)
  have A : B.Q.Readings := B.readings (source R h N (at_second R h N))
  exact Price44.Test.close (inputs B.early (charges B.Q A))

/-- On the 56 ending, the previous seven-contact comparison forces
the opposite, closed inequality. Equality is retained. -/
theorem small {K : Box 8} {W : Witness K}
    {t a b u v x y m p : Fin W.chart.rows} (R : W.Regular)
    (h : Bridge112.Pattern W.chart W.left W.right false t a b u v x y m p)
    (N : Lower44.Normal W false (Lower44.place R h.2)) :
    let P := Bridge112.data R h N
    N.L.p * (P.h + P.j) ≤ 2 * N.L.m * P.h * P.j := by
  apply le_of_not_gt
  intro hs
  let B := basis R h N (at_second R h N)
  haveI : B.Q.Tight := B.tight hs
  have A : B.Q.Readings := B.readings (source R h N (at_second R h N))
  exact Price44.Test.close (inputs B.early (charges B.Q A))

def test (k : PhaseChart) (c : ℕ × ℕ) : Bool :=
  let i := Early.position k
  decide (Bridge112.Pattern k c.1 c.2 true (i 0) (i 1) (i 2) (i 3)
    (i 4) (i 5) (i 6) (i 7) (i 8))

def directList := Triple.directList.filter (fun c => !(test .positive c))

theorem lists : directList = [(2,6),(3,6),(4,6),(4,8)] := by decide +kernel

theorem rejected {K : Box 8} (W : Witness K) : test W.chart W.cuts = false := by
  apply decide_eq_false
  exact exclude (W := W)

theorem keep_positive {K : Box 8} (u : Shift.Run K) (hc : u.cuts ∈ Triple.directList) :
    u.cuts ∈ directList := by
  have he := rejected (u.s 0).witness
  rw [u.chart,u.repeated] at he
  exact List.mem_filter.mpr ⟨hc,by simp [he]⟩

end
end SPR.N8.Shared44
