import SPR.N9.Ratio.Bounds

/-!
# Residual after three marked contacts

Positive readings are carried through the factorization. All formulas
retain the same residual polynomial, including when its degree drops.
-/

namespace SPR.N9.Ratio

open Polynomial SPR.General.RadiusBound

variable {P L : ℝ[X]} {a b c x y : ℝ}

structure Peel (P L : ℝ[X]) (a b c : ℝ) : Prop where
  sheet : Sheet L 3
  factor : P = (nodeProduct ![a,b,c])^2 * L
  zero : ∀ i : Fin 3, P.eval (![a,b,c] i) = 0

theorem Sheet.peel (h : Sheet P 9) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (za : P.eval a = 0) (zb : P.eval b = 0) (zc : P.eval c = 0) :
    ∃ L, Peel P L a b c := by
  have hr : StrictMono ![a,b,c] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    exact hbc
  have hp (i : Fin 3) : 0 < ![a,b,c] i := ha.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 3) : P.eval (![a,b,c] i) = 0 := by
    fin_cases i
    · exact za
    · exact zb
    exact zc
  obtain ⟨q,hq,hs⟩ := Sheet.divide (m := 3) h hr.injective hp hz
  exact ⟨q,hs,hq,hz⟩

namespace Peel

variable (h : Peel P L a b c)

include h

theorem pos (hp : 0 < P.eval x) : 0 < L.eval x := by
  rw [h.factor,eval_mul,eval_pow] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem rate (hx : 0 < P.eval x) (hy : 0 < P.eval y) :
    growth x y P = 2 * (step x y a + step x y b + step x y c) + growth x y L := by
  let r := ![a,b,c]
  have avoid {t} (ht : 0 < P.eval t) (i) : t ≠ r i := fun ht' ↦ ht.ne' (ht' ▸ h.zero i)
  have hn {t} (ht : 0 < P.eval t) : ((nodeProduct r)^2).eval t ≠ 0 := by
    rw [eval_pow]
    exact pow_ne_zero _ (nodes_ne (avoid ht))
  rw [h.factor,growth_mul (hn hx) (hn hy) (h.pos hx).ne' (h.pos hy).ne',
    growth_sq,node_growth (avoid hx) (avoid hy),Fin.sum_univ_three]
  rfl

end Peel
end SPR.N9.Ratio

