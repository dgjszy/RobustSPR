import SPR.N6.Two.All
import SPR.General.Constant.Count
import SPR.N4.Proper.ThroughFour
import SPR.N5.FixedFirst.Positions

/-!
# Exact count classification for the auxiliary lower degree problem
-/

namespace SPR.N6.Two

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

open General.Constant

variable {k : ℕ}

/-- Strict failure already forces the indicated lower bounds. -/
theorem necessary (hn : 1 ≤ n) (h : Occurs n k NoProper) :
    k ≤ n + 1 ∧ (n = 5 ∧ 3 ≤ k ∨ 6 ≤ n ∧ 2 ≤ k) := by
  obtain ⟨S,rfl,L,hs,hm,hf⟩ := h
  refine ⟨by simpa using S.card_le_univ,?_⟩
  have hp : 5 ≤ n := by
    by_contra! ht
    exact hf (N4.Proper.through_four hn (by omega) L hs)
  rcases hp.eq_or_lt with he | he
  · subst n
    left
    refine ⟨rfl,?_⟩
    by_contra! hc
    obtain ⟨b,hd,hw⟩ := N5.Block.two S (by omega) hs (fun i h ↦ (hm i).mp h)
    exact hf ⟨b,by omega,hw⟩
  exact Or.inr ⟨he,hf.two hn hs (fun i h ↦ (hm i).mp h)⟩

private theorem fifth (hv : ∀ L : RawBox 5, L.Stable → L.Solved)
    (hl : 3 ≤ k) (hu : k ≤ 6) : Occurs 5 k NeedsDegree := by
  let S : Finset (Fin 6) := {0,1,4}
  have hc : S.card = 3 := by decide
  obtain ⟨T,ht,_,hk⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ S) (hc.trans_le hl) (by simpa using hu)
  obtain ⟨L,hs,hm,hn⟩ := N5.FixedFirst.realize T
    ⟨ht (by decide),ht (by decide),ht (by decide)⟩
  refine ⟨T,hk,L,hs,hm,hv L hs,fun b hb hd ↦ ?_⟩
  obtain ⟨a,ha,w,hw,he⟩ := hn b hb (by omega)
  exact ⟨a,ha,w,hw.ne',he⟩

private theorem later (hg : box.Solved) (hn : 6 ≤ n)
    (hl : 2 ≤ k) (hu : k ≤ n + 1) : Occurs n k NeedsDegree := by
  let i : Fin (n + 1) := ⟨n - 1,by omega⟩
  let j : Fin (n + 1) := ⟨n - 4,by omega⟩
  have hne : i ≠ j := by simp [i,j]; omega
  have hc : ({i,j} : Finset (Fin (n + 1))).card = 2 := by simp [hne]
  obtain ⟨T,ht,_,hk⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ _) (hc.trans_le hl) (by simpa using hu)
  have hpos (r : Fin (n + 1)) (hr : r.val = n - 1 ∨ r.val = n - 4) : r ∈ T := by
    apply ht
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact hr.imp (fun h ↦ Fin.ext h) (fun h ↦ Fin.ext h)
  obtain ⟨L,hs,hw,hm,hb⟩ := proper hg hn T hpos
  exact ⟨T,hk,L,hs,hm,hw,hb⟩

theorem sufficient (hv : ∀ L : RawBox 5, L.Stable → L.Solved) (hg : box.Solved)
    (h : k ≤ n + 1 ∧ (n = 5 ∧ 3 ≤ k ∨ 6 ≤ n ∧ 2 ≤ k)) : Occurs n k NeedsDegree := by
  rcases h with ⟨hu,⟨rfl,hl⟩ | ⟨hn,hl⟩⟩
  · exact fifth hv hl hu
  exact later hg hn hl hu

end
end SPR.N6.Two
