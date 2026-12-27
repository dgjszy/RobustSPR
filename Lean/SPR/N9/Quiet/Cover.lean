import SPR.N9.Quiet.Form

/-!
# Independent unbounded gaps and the two closed ratio coordinates
-/
namespace SPR.N9.Quiet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

theorem certified {m : ℕ} (hm : check m = true) {p q b h : ℝ}
    (hp : 0 < p) (hq : p < q) (hb : 0 < b) (hh : b < h)
    (hl : 1 / 2 ≤ h) (hu : h ≤ 1) : 0 ≤ raw m p q b h := by
  have hn := hb.trans hh
  have ht : LowJet.Unit (2 * h - 1) := ⟨by linarith only [hl],by linarith only [hu]⟩
  have hr : LowJet.Unit (b / h) := ⟨(div_pos hb hn).le,(div_le_one hn).mpr hh.le⟩
  have he : On 2 (cell m) := closer (closer (fun x hx _ => Radix.sound hm x hx))
  have hs : 0 ≤ value (pt p (q - p) (b / h) (2 * h - 1) 0 0) (cell m) := by
    apply he
    · intro j
      match j with
      | 0 => exact hp.le
      | 1 => exact (sub_pos.mpr hq).le
      | 2 => exact hr.1
      | 3 => exact ht.1
      | 4 | 5 | _ + 6 => exact le_rfl
    intro j hj
    match j with
    | 0 | 1 => omega
    | 2 => exact hr.2
    | 3 => exact ht.2
    | 4 | 5 | _ + 6 => exact zero_le_one
  unfold cell at hs
  have hv : 0 ≤ value (pt p (q - p) (b / h) h 0 0)
      (subAt 2 (.var 2 * .var 3) (N 1) (start m)) := by
    refine pull hs ?_ ?_ ?_
    · norm_num [N,value]
    · norm_num [N,value,pt]; ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  have hw : 0 ≤ value (pt p (q - p) b h 0 0) (start m) := by
    refine pull hv ?_ ?_ ?_
    · norm_num [N,value]
    · simp only [N,value,pt,Nat.cast_one,mul_one,div_mul_cancel₀ _ hn.ne']
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  have hv : 0 ≤ raw m p (p + (q - p)) b h := by
    unfold start raw at hw
    unfold raw
    by_cases h₀ : m = 0
    · simp only [h₀,↓reduceIte] at hw ⊢
      exact hw
    by_cases h₁ : m = 1
    · simp only [h₁,↓reduceIte] at hw ⊢
      exact hw
    simp only [h₀,h₁,↓reduceIte] at hw ⊢
    exact hw
  rwa [add_sub_cancel] at hv
end
end SPR.N9.Quiet
