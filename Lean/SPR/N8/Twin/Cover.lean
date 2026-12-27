import SPR.N8.Twin.Reject
import SPR.N8.Twin.SevenTable
import SPR.N8.Twin.FourTable

/-!
# Applying the two kernel-verified covers
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

def point (R : Region) : ℕ → ℝ
  | 0 => R.x
  | 1 => R.s
  | 2 => R.u
  | 3 => R.v
  | _ => 0

theorem start (R : Region) (f : Bool)
    (hx : (if f then (1 / 64 : ℝ) else 1 / 32) ≤ R.x) : In (point R) (initial f) := by
  rintro (_|_|_|_|i)
  · cases f <;> refine ⟨⟨R.xp.le,?_⟩,⟨R.xp.le,?_⟩⟩ <;>
      norm_num [point,initial,Span.lo,Span.hi] at hx ⊢ <;> linarith only [hx,R.xl]
  · refine ⟨⟨R.sp.le,?_⟩,⟨R.sp.le,?_⟩⟩ <;>
      norm_num [point,initial,Span.lo,Span.hi] <;> linarith only [R.sp,R.sl]
  · refine ⟨⟨R.up.le,?_⟩,⟨R.up.le,?_⟩⟩ <;>
      norm_num [point,initial,Span.lo,Span.hi] <;> linarith only [R.up,R.ul]
  · refine ⟨⟨R.vp.le,?_⟩,⟨R.vp.le,?_⟩⟩ <;>
      norm_num [point,initial,Span.lo,Span.hi] <;> linarith only [R.vp,R.vl']
  · change Span.Has ⟨0,0,1⟩ 0
    refine ⟨⟨le_rfl,?_⟩,⟨le_rfl,?_⟩⟩ <;> norm_num [Span.lo,Span.hi]

theorem covered (R : Region) (f : Bool) (he : f = true ↔ 0 < R.e)
    (hx : (if f then (1 / 64 : ℝ) else 1 / 32) ≤ R.x) : R.price + R.e ≤ 1 := by
  by_contra! ht
  have h : ∀ i b, In (point R) b → ok f i b = false := by
    intro i b hb
    have hh : Inside R b :=
      ⟨(hb 0).1,(hb 0).2,(hb 1).1,(hb 1).2,(hb 2).1,(hb 2).2,(hb 3).1,(hb 3).2⟩
    exact hh.no ht f he i
  have hb := start R f hx
  cases f
  · exact reject h hb tree7
  · exact reject h hb tree4

end Test

end
end SPR.N8.Twin
