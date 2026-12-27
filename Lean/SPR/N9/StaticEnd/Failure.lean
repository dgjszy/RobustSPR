import SPR.N9.StaticEnd.Circuit

/-!
# A circuit produces a genuine stable interval counterexample

Strictness at the leading coefficient comes from strictness at finite
frequencies and exact degree, with the original quantifiers unchanged.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound
open Bands SPR.N8.View

variable (M : Pack) {b : ℝ[X]}

theorem direct_prices (hd : 0 < b.coeff 0)
    (h : ∀ a, M.box.Contains a → ∀ w : ℝ, 0 < ratioRe a b w)
    (e o : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 < (M.axes false false e).eval t * (evenAxis b).eval t +
      t * (M.axes false true o).eval t * (oddAxis b).eval t := by
  simp only [Pack.axes, Bool.false_eq_true, ↓reduceIte, ← M.physical]
  rcases ht.eq_or_lt with rfl|hp
  · rw [zero_mul, zero_mul, add_zero]
    apply mul_pos (edge_zero M.stable _ _)
    simpa [← coeff_zero_eq_eval_zero, coeff_evenAxis] using hd
  exact test_at M.stable h _ _ hp

theorem reverse_prices (hd : b.natDegree = 9) (hp : 0 < b.coeff 9)
    (h : ∀ a, M.box.Contains a → ∀ w : ℝ, 0 < ratioRe a b w)
    (e o : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 < (M.axes true false e).eval t * ((oddAxis b).reflect 4).eval t +
      t * (M.axes true true o).eval t * ((evenAxis b).reflect 4).eval t := by
  rcases ht.eq_or_lt with rfl|hv
  · rw [zero_mul, zero_mul, add_zero]
    apply mul_pos
    · rw [Pack.axes, if_pos rfl, ← coeff_zero_eq_eval_zero, coeff_reflect]
      exact M.top _ _
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, show revAt 4 0 = 4 by rfl, coeff_oddAxis]
    norm_num
    exact hp
  simp only [Pack.axes, ↓reduceIte, Bool.not_false, Bool.not_true, ← M.physical]
  exact reversed_at M.stable hd h _ _ hv

namespace Circuit
variable (C : Circuit)

/-- No SPR numerator on the explicitly rebuilt independent box. -/
theorem obstruction : ¬ C.M.box.HasSPR := by
  intro hs
  obtain ⟨b,hd,h₀,h₉,hb⟩ := Box.exists_numerator_of_strictRows C.M.stable
    (Box.strictRows_of_hasSPR C.M.stable hs)
  have hh : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hd.le
  have ho : (oddAxis b).natDegree ≤ 4 := oddAxis_degree_le hd.le
  have ht (i : Fin 10) : 0 ≤ C.t i := C.start.trans (C.ordered.monotone (Fin.zero_le i))
  cases he : C.rev
  · apply C.reject hh ho
    rw [he]
    exact fun e o i => direct_prices C.M h₀ hb e o (ht i)
  · apply C.reject (ev_degree true ho) (ev_degree true hh)
    rw [he]
    exact fun e o i => reverse_prices C.M hd h₉ hb e o (ht i)

include C in
theorem failure : ¬ SPR.General.P 9 :=
  fun hp => C.obstruction (hp C.M.box C.M.stable)

end Circuit
end
end SPR.N9.StaticEnd
