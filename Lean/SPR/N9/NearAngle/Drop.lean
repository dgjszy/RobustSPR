import SPR.N9.NearTable.Formula

/-!
# Finite difference for the angular bound on the last projection
-/

noncomputable section
namespace SPR.N9.NearAngle

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone NearTable

def difference {R : Type} [Add R] [Sub R] [Mul R] [NatCast R] (z D w m t : R) :=
  let C := z + D
  let n := z + N 1
  let H := m + t
  I₁ C w z m n (z + m) * I₀ C w H n (z + H) - I₁ C w z H n (z + H) * I₀ C w m n (z + m)

def test := difference (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4)

theorem checked : Radix.check 5 test := by decide +kernel

theorem drop {C z w m H n : ℝ} (hz : 0 < z) (hc : z < C) (hw : 0 < w)
    (hm : 0 < m) (ht : m < H) (hn : n = z + 1) :
    I₁ C w z H n (z + H) * I₀ C w m n (z + m) ≤
      I₁ C w z m n (z + m) * I₀ C w H n (z + H) := by
  have h : 0 ≤ difference z (C - z) w m (H - m) := by
    apply Radix.sound checked (Cross.Cone.args z (C - z) w m (H - m) 0)
    rintro (_|_|_|_|_|j)
    · exact hz.le
    · exact sub_nonneg.mpr hc.le
    · exact hw.le
    · exact hm.le
    · exact sub_nonneg.mpr ht.le
    · exact le_rfl
  simpa only [difference,N,Nat.cast_one,add_sub_cancel,add_sub_cancel_left,← hn,
    sub_nonneg] using h

end SPR.N9.NearAngle
end
