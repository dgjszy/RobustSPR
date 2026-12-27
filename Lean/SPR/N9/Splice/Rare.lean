import SPR.N9.Splice.Profile

/-!
# Only countably many shifts admit a degree drop
-/
namespace SPR.N9.Splice
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

/-- Nine rational separators suffice. They may depend arbitrarily on the
run and need no uniform bound on the separation of its ten rows. -/
def Bad (M : Profile) (x : ℝ) : Prop :=
  ∃ (K : Box 9) (b : ℝ[X]) (u : Run K b) (a : ℝ), Fits M x u a ∧ Pins u ∧
    u.weak.natDegree ≤ 8

def Marks {K : Box 9} {b : ℝ[X]} (u : Run K b) (q : Fin 9 → ℚ) :=
  ∀ i, u.t i.castSucc < (q i : ℝ) ∧ (q i : ℝ) < u.t i.succ

theorem rare (M : Profile) : {x | Bad M x}.Countable := by
  let I := {x | Bad M x}
  choose K b u a hu hp hd using fun x : I ↦ (show Bad M x.val from x.property)
  have hex (x : I) : ∃ q, Marks (u x) q := by
    choose q hq using fun i : Fin 9 ↦
      exists_rat_btwn ((u x).strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    exact ⟨q,hq⟩
  choose q hq using hex
  apply countable_coe_iff.mp
  refine Function.Injective.countable (f := q) ?_
  intro x y he
  apply Subtype.ext
  by_contra hn
  rcases le_total (a y) (a x) with hs|hs
  · refine conflict ((hu x).shared (hu y)) (hp x) (hp y) (hd x) (hd y) ?_
      (fun _ _ ↦ (hu x).falling (hu y) hn hs)
    intro i
    exact (hq x i).1.trans (by rw [he]; exact (hq y i).2)
  refine conflict ((hu y).shared (hu x)) (hp y) (hp x) (hd y) (hd x) ?_
    (fun _ _ ↦ (hu y).falling (hu x) (Ne.symm hn) hs)
  intro i
  exact (hq y i).1.trans (by rw [← he]; exact (hq x i).2)

end
end SPR.N9.Splice
