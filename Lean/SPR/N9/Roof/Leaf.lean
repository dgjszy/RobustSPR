import SPR.N9.Roof.Param

/-!
# All seven terminal tests at the same five coordinates
-/

namespace SPR.N9.Roof

noncomputable section

open SPR.N8 SPR.N8.Horizontal SPR.N8.Horizontal.Test Certificate.Grid

theorem rejected (F : Scale) (hc : Interior F) (i : ℕ) (b : Cell) (h : In (coordinates F) b) :
    gate i b = false := by
  cases he : valid b with
  | false => simp [gate,ok,he]
  | true =>
    have hp := he
    simp only [valid,decide_eq_true_eq,positive] at hp
    obtain ⟨⟨⟨⟨p₀,p₁⟩,p₂⟩,p₃⟩,p₄⟩ := hp
    have ht : Inside F b := by
      refine ⟨h,?_⟩
      intro j hj
      interval_cases j <;> assumption
    match i with
    | 5 => simpa [gate,ok,he] using ht.k_ok
    | 6 => simpa [gate,ok,he] using ht.pay_ok
    | 7 => simpa [gate,ok,he] using ht.half_ok
    | 8 => simpa [gate,he] using mid_reject ht hc
    | 9 => simpa [gate,ok,he] using ht.right_ok
    | 10 => simpa [gate,ok,he] using ht.left_ok false
    | 11 => simpa [gate,ok,he] using ht.left_ok true
    | 0 | 1 | 2 | 3 | 4 | _+12 => simp [gate,ok,he]

end
end SPR.N9.Roof
