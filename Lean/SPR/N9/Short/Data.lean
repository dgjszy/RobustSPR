import SPR.N9.Shift.Phase
import SPR.N9.Shift.Products

/-!
# A single missing highest coefficient

The true axes have four roots each. The weak odd axis has exactly
the three positions 2, 4 and 6 when there is a marked row.
-/

namespace SPR.N9.Short

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

noncomputable section

structure Data where
  P : Bool → ℝ[X]
  A : Bool → Bool → ℝ[X]
  w : ℕ → ℝ
  z : Bool → Bool → Fin 4 → ℝ

namespace Data

variable (D : Data)

def W (e : Bool) := D.A e true - D.A e false

def Q (u v : Bool) := D.P false * D.A false u + X * D.P true * D.A true v

/-- Physical facts used on the chart with the missing last root. -/
structure Valid : Prop where
  hi : (D.P false).natDegree ≤ 4
  lo : (D.P true).natDegree ≤ 3
  lead : 0 < (D.P false).coeff 4
  start : 0 < (D.P false).eval 0
  edge : ∀ e u, (D.A e u).natDegree ≤ 4
  top : ∀ e u, 0 < (D.A e u).coeff 4
  initial : ∀ e u, 0 < (D.A e u).eval 0
  widths : ∀ e k, 0 ≤ (D.W e).coeff k
  pos : ∀ e t, 0 < t → 0 < (D.W e).eval t
  sheet : ∀ u v, Sheet (D.Q u v) 8
  wpos : ∀ i, 1 ≤ i → i ≤ 7 → 0 < D.w i
  weak : ∀ e i, 1 ≤ i → i ≤ 7 → i % 2 = (!e).toNat → (D.P e).eval (D.w i) = 0
  zpos : ∀ e u i, 0 < D.z e u i
  root : ∀ e u i, (D.A e u).eval (D.z e u i) = 0
  bands : ∀ e u f v i j, level e i < level f j → D.z e u i < D.z f v j
  order : ∀ e i, D.z e (early i) i < D.z e (!early i) i
  mono : ∀ i j, 1 ≤ i → i < j → j ≤ 7 → D.w i < D.w j
  before : ∀ e u k i, 1 ≤ i → i ≤ 7 → i % 2 = e.toNat →
    i < level e k → D.w i < D.z e u k
  after : ∀ e u k i, 1 ≤ i → i ≤ 7 → i % 2 = e.toNat →
    level e k < i → D.z e u k < D.w i

end Data

/-- All readings are at a marked positive finite position. -/
structure Pin (D : Data) (r : ℕ) (up : Bool) where
  t : ℝ
  pos : 0 < t
  left : ∀ i, 1 ≤ i → i ≤ r → D.w i < t
  right : ∀ i, r < i → i ≤ 7 → t < D.w i
  before : ∀ e u k, choice e r = u → (if up then r + 1 else r - 1) < level e k →
    t < D.z e u k
  after : ∀ e u k, choice e r = u → level e k ≤ (if up then r + 1 else r - 1) →
    D.z e u k < t
  sign : ∀ e, Signed (!(choice e r)) ((D.P e).eval t)
  zero : ∀ u v, choice false r = u → choice true r = v → (D.Q u v).eval t = 0

end
end SPR.N9.Short

