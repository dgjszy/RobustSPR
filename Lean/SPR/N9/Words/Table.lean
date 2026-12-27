import SPR.N9.Words.Necessary

/-!
# A complete finite table from the three cut positions

The table is defined by the tests themselves. Membership and both
directions of the physical reduction are proved without a numerical
oracle. The separate counts are evaluated by the Lean kernel.
-/

namespace SPR.N9

open Polynomial SPR.General

namespace Chart

/-- The last cut is unused on the four negative-start compact charts. -/
def tails (k : Chart) : List ℕ :=
  if k = positive then List.range 11 else [10]

/-- The first two cuts are chosen in nondecreasing order, allowing equality. -/
def slice (k : Chart) (r : ℕ) : List Pattern :=
  (List.range (r + 1)).flatMap fun q ↦
    (List.range (q + 1)).map fun p ↦ ⟨k,p,q,r⟩

def table (k : Chart) : List Pattern :=
  (k.tails.flatMap k.slice).filter fun d ↦ decide d.accepted

theorem mem_slice {k : Chart} {r : ℕ} {d : Pattern} :
    d ∈ k.slice r ↔ d.chart = k ∧ d.p ≤ d.q ∧ d.q ≤ r ∧ d.r = r := by
  cases d with
  | mk a p q t =>
    simp only [slice,List.mem_flatMap,List.mem_range,List.mem_map,Pattern.mk.injEq]
    constructor
    · rintro ⟨y,hy,x,hx,rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,Nat.le_of_lt_succ hx,Nat.le_of_lt_succ hy,rfl⟩
    · rintro ⟨rfl,hx,hy,rfl⟩
      exact ⟨_,Nat.lt_succ_of_le hy,_,Nat.lt_succ_of_le hx,rfl,rfl,rfl,rfl⟩

theorem mem_table {k : Chart} {d : Pattern} :
    d ∈ k.table ↔ d.chart = k ∧ d.accepted := by
  rw [table,List.mem_filter,List.mem_flatMap,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,_,hm⟩,ha⟩
    exact ⟨(mem_slice.mp hm).1,ha⟩
  · rintro ⟨rfl,ha⟩
    obtain ⟨hp,hq,hr,hn,_⟩ := ha.1
    refine ⟨⟨d.r,?_,mem_slice.mpr ⟨rfl,hp,hq,rfl⟩⟩,ha⟩
    unfold tails
    split
    · exact List.mem_range.mpr (Nat.lt_succ_of_le hr)
    · next h => exact List.mem_singleton.mpr (hn h)

end Chart

/-- All initial candidates in canonical chart order. -/
def initial : List Pattern :=
  [Chart.positive,.negative,.origin,.infinity,.both].flatMap Chart.table

theorem mem_initial {d : Pattern} : d ∈ initial ↔ d.accepted := by
  rw [initial,List.mem_flatMap]
  constructor
  · rintro ⟨_,_,h⟩
    exact (Chart.mem_table.mp h).2
  · intro h
    exact ⟨d.chart,by cases d.chart <;> simp,Chart.mem_table.mpr ⟨rfl,h⟩⟩

theorem initial_iff :
    ¬ P 9 ↔ ∃ K : Box 9, (∀ j, K.lower j < K.upper j) ∧
      ∃ (b : ℝ[X]) (d : Pattern), d ∈ initial ∧ Nonempty (Realization K b d) := by
  rw [pattern_iff]
  constructor
  · rintro ⟨K,hw,b,d,⟨R⟩⟩
    exact ⟨K,hw,b,d,mem_initial.mpr R.accepted,⟨R⟩⟩
  · rintro ⟨K,hw,b,d,_,h⟩
    exact ⟨K,hw,b,d,h⟩

end SPR.N9

