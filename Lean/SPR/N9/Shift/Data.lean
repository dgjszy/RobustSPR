import SPR.N9.Ratio.Axes
import SPR.N9.Ratio.Signed

/-!
# Physical data after shifting the missing end

The weak even polynomial has been divided by t. Its degree is at
most three. No coefficient normalization of the true axes is made.
Both true widths are allowed to be quartic.
-/

namespace SPR.N9.Shift

open Polynomial Bands Ratio

noncomputable section

/-- Numbering after choosing the zero chart. The weak roots have
phase indices 2 through 8. -/
structure Data where
  P : Bool → ℝ[X]
  A : Bool → Bool → ℝ[X]
  w : ℕ → ℝ
  z : Bool → Bool → Fin 4 → ℝ

namespace Data

variable (D : Data)

def W (axis : Bool) := D.A axis true - D.A axis false

def Q (u v : Bool) := D.P false * D.A false u + D.P true * D.A true v

/-- The two blocks and true axes are those of the same source. -/
structure Valid : Prop where
  lo : (D.P false).natDegree ≤ 3
  hi : (D.P true).natDegree ≤ 4
  lead : 0 < (D.P true).coeff 4
  deg : ∀ e u, (D.A e u).natDegree ≤ 4
  top : ∀ e u, 0 < (D.A e u).coeff 4
  widths : ∀ e k, 0 ≤ (D.W e).coeff k
  pos : ∀ e t, 0 < t → 0 < (D.W e).eval t
  sheet : ∀ u v, Sheet (D.Q u v) 8
  wpos : ∀ i, 2 ≤ i → i ≤ 8 → 0 < D.w i
  weak : ∀ e i, 2 ≤ i → i ≤ 8 → i % 2 = (!e).toNat → (D.P e).eval (D.w i) = 0
  zpos : ∀ e u i, 0 < D.z e u i
  root : ∀ e u i, (D.A e u).eval (D.z e u i) = 0
  bands : ∀ e u f v i j, level e i < level f j → D.z e u i < D.z f v j
  order : ∀ e i, D.z e (early i) i < D.z e (!early i) i
  mono : ∀ i j, 2 ≤ i → i < j → j ≤ 8 → D.w i < D.w j
  before : ∀ e u k i, 2 ≤ i → i ≤ 8 → i % 2 = e.toNat →
    i < level e k → D.w i < D.z e u k
  after : ∀ e u k i, 2 ≤ i → i ≤ 8 → i % 2 = e.toNat →
    level e k < i → D.z e u k < D.w i

end Data

/-- A single physical row with its original cell and height
in the chosen direction. Only internal cells are used. -/
structure Pin (D : Data) (r : ℕ) (up : Bool) where
  t : ℝ
  pos : 0 < t
  left : ∀ i, 2 ≤ i → i ≤ r → D.w i < t
  right : ∀ i, r < i → i ≤ 8 → t < D.w i
  before : ∀ e u k, choice e r = u → (if up then r + 1 else r - 1) < level e k →
    t < D.z e u k
  after : ∀ e u k, choice e r = u → level e k ≤ (if up then r + 1 else r - 1) →
    D.z e u k < t
  sign : ∀ e, Signed (!(choice e r)) ((D.P e).eval t)
  zero : ∀ u v, choice false r = u → choice true r = v → (D.Q u v).eval t = 0

namespace Data

variable {D : Data}

/-- The degree bound follows from the compact chart, including the origin. -/
theorem sheet_of_pos (hp : (D.P false).natDegree ≤ 3) (hq : (D.P true).natDegree ≤ 4)
    (hd : ∀ e u, (D.A e u).natDegree ≤ 4) {u v : Bool}
    (hn : ∀ t, 0 < t → 0 ≤ (D.Q u v).eval t) : Sheet (D.Q u v) 8 := by
  refine ⟨?_,extend_nonneg _ hn⟩
  apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_mul_le.trans ((Nat.add_le_add hp (hd _ _)).trans (by decide)))
    (natDegree_mul_le.trans (Nat.add_le_add hq (hd _ _)))

theorem Valid.upper (h : D.Valid) (e u : Bool) {i j : Fin 4} (hij : i < j) :
    D.z e u i < D.z e u j := by
  apply h.bands e u e u i j
  unfold level
  omega

end Data
end
end SPR.N9.Shift

