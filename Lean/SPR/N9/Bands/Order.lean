import SPR.N9.Bands.Roots
import SPR.N9.Bands.Signed

/-!
# Signs and order within the eight true bands

Number the roots of each axis from zero. On an even index the low
endpoint crosses first, and on an odd index the high endpoint does.
The proof uses one product with the current factor removed.
-/

namespace SPR.N9.Bands

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound

noncomputable section

variable {K : Box 9} {b : ℝ[X]} (hs : K.Stable)

/-- Axis label of the first crossing, on either parity. -/
def early (i : Fin 4) : Bool := i.val % 2 == 1

theorem root_value (odd u : Bool) (x : ℝ) :
    (edge K odd u).eval x =
      (edge K odd u).leadingCoeff * ∏ j, (x - root hs odd u j) := by
  have he := congrArg (eval x) (root_factor hs odd u)
  simpa only [eval_C_mul,eval_prod,eval_sub,eval_X,eval_C] using he

/-- The opposite endpoint at an endpoint zero has a strict sign. -/
theorem other_end (h : Reference K b) (odd u : Bool) (i : Fin 4) :
    Signed (!u) ((edge K odd (!u)).eval (root hs odd u i)) := by
  have he := h.edge_lt odd (root_pos hs odd u i)
  cases u
  · rw [root_eval hs] at he
    exact he
  · rw [root_eval hs] at he
    exact he

private theorem erased_sign (odd : Bool) (i : Fin 4) :
    Signed (early i)
      (∏ j ∈ Finset.univ.erase i, (root hs odd false i - root hs odd true j)) := by
  let s := (Finset.univ : Finset (Fin 4)).erase i
  let sign (j : Fin 4) : ℝ := if i < j then -1 else 1
  have he : (∏ j ∈ s, sign j) = (-1 : ℝ) ^ (3 - i.val) := by
    have hset : s.filter (fun j ↦ i < j) = Finset.Ioi i := by
      ext j
      simp only [s,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_Ioi]
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨h.ne',h⟩⟩
    simp [sign,Finset.prod_ite,hset,Fin.card_Ioi]
  have hn : early i = ((3 - i.val) % 2 == 0) := by fin_cases i <;> decide
  rw [hn]
  apply Signed.of_power
  rw [← he]
  unfold s
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j hj
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
  · rw [show sign j = 1 from if_neg h.not_gt,one_mul]
    exact sub_pos.mpr (separate hs odd true false h)
  · rw [show sign j = -1 from if_pos h,neg_one_mul,neg_pos]
    exact sub_neg.mpr (separate hs odd false true h)

/-- Strict ordering does not require every interval to have positive width. -/
theorem band_order (h : Reference K b) (odd : Bool) (i : Fin 4) :
    root hs odd (early i) i < root hs odd (!early i) i := by
  have hh := h.edge_lt odd (root_pos hs odd false i)
  rw [root_eval hs,root_value hs odd true] at hh
  have hp := pos_of_mul_pos_right hh (edge_lead hs odd true).le
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)] at hp
  have ht := (erased_sign hs odd i).of_product hp
  cases he : early i
  · rw [he] at ht
    exact sub_neg.mp ht
  · rw [he] at ht
    exact sub_pos.mp ht

private theorem sign_odd_at_even (u v : Bool) (i : Fin 4) :
    Signed (!early i) ((edge K true v).eval (root hs false u i)) := by
  rw [root_value hs]
  apply Signed.left _ (edge_lead hs _ _)
  let sign (j : Fin 4) : ℝ := if i ≤ j then -1 else 1
  have he : (∏ j, sign j) = (-1 : ℝ) ^ (4 - i.val) := by
    have hset : Finset.univ.filter (fun j ↦ i ≤ j) = Finset.Ici i := by ext; simp
    simp [sign,Finset.prod_ite,hset,Fin.card_Ici]
  have hn : (!early i) = ((4 - i.val) % 2 == 0) := by fin_cases i <;> decide
  rw [hn]
  apply Signed.of_power
  rw [← he,← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j _
  rcases le_or_gt i j with h | h
  · rw [show sign j = -1 from if_pos h,neg_one_mul,neg_pos]
    exact sub_neg.mpr (before_odd hs u v h)
  · rw [show sign j = 1 from if_neg h.not_ge,one_mul]
    exact sub_pos.mpr (before_even hs v u h)

private theorem sign_even_at_odd (v u : Bool) (i : Fin 4) :
    Signed (early i) ((edge K false u).eval (root hs true v i)) := by
  rw [root_value hs]
  apply Signed.left _ (edge_lead hs _ _)
  let sign (j : Fin 4) : ℝ := if i < j then -1 else 1
  have he : (∏ j, sign j) = (-1 : ℝ) ^ (3 - i.val) := by
    have hset : Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i := by ext; simp
    simp [sign,Finset.prod_ite,hset,Fin.card_Ioi]
  have hn : early i = ((3 - i.val) % 2 == 0) := by fin_cases i <;> decide
  rw [hn]
  apply Signed.of_power
  rw [← he,← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j _
  rcases lt_or_ge i j with h | h
  · rw [show sign j = -1 from if_pos h,neg_one_mul,neg_pos]
    exact sub_neg.mpr (before_even hs v u h)
  · rw [show sign j = 1 from if_neg h.not_gt,one_mul]
    exact sub_pos.mpr (before_odd hs u v h)

/-- The sign of the other axis is independent of its chosen endpoint. -/
theorem cross_sign (odd u v : Bool) (i : Fin 4) :
    Signed (odd == early i) ((edge K (!odd) v).eval (root hs odd u i)) := by
  cases odd
  · simpa using sign_odd_at_even hs u v i
  · simpa using sign_even_at_odd hs u v i

end
end SPR.N9.Bands

