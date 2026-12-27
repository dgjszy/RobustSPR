import SPR.N9.Shift.Phase
import SPR.N9.Shift.Products

/-!
# Both orientations with all four ordinary quartics

Even and odd weak axes are stored without the extra t. This
makes reciprocal reversal simultaneous for all ordinary axes.
-/

namespace SPR.N9.Normal

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {up : Bool}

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

/-- Physical facts used on either side of the same regular witness. -/
structure Valid : Prop where
  deg : ∀ e, (D.P e).natDegree ≤ 4
  lead : ∀ e, 0 < (D.P e).coeff 4
  start : ∀ e, 0 < (D.P e).eval 0
  edge : ∀ e u, (D.A e u).natDegree ≤ 4
  top : ∀ e u, 0 < (D.A e u).coeff 4
  initial : ∀ e u, 0 < (D.A e u).eval 0
  widths : ∀ e k, 0 ≤ (D.W e).coeff k
  pos : ∀ e t, 0 < t → 0 < (D.W e).eval t
  sheet : ∀ u v, Sheet (D.Q u v) 9
  wpos : ∀ i, 1 ≤ i → i ≤ 8 → 0 < D.w i
  weak : ∀ e i, 1 ≤ i → i ≤ 8 → i % 2 = (!e).toNat → (D.P e).eval (D.w i) = 0
  zpos : ∀ e u i, 0 < D.z e u i
  root : ∀ e u i, (D.A e u).eval (D.z e u i) = 0
  bands : ∀ e u f v i j, level e i < level f j → D.z e u i < D.z f v j
  order : ∀ e i, D.z e (early i) i < D.z e (!early i) i
  mono : ∀ i j, 1 ≤ i → i < j → j ≤ 8 → D.w i < D.w j
  before : ∀ e u k i, 1 ≤ i → i ≤ 8 → i % 2 = e.toNat →
    i < level e k → D.w i < D.z e u k
  after : ∀ e u k i, 1 ≤ i → i ≤ 8 → i % 2 = e.toNat →
    level e k < i → D.z e u k < D.w i

end Data

/-- All readings are at a marked positive finite position. -/
structure Pin (D : Data) (r : ℕ) (up : Bool) where
  t : ℝ
  pos : 0 < t
  left : ∀ i, 1 ≤ i → i ≤ r → D.w i < t
  right : ∀ i, r < i → i ≤ 8 → t < D.w i
  before : ∀ e u k, choice e r = u → (if up then r + 1 else r - 1) < level e k →
    t < D.z e u k
  after : ∀ e u k, choice e r = u → level e k ≤ (if up then r + 1 else r - 1) →
    D.z e u k < t
  sign : ∀ e, Signed (!(choice e r)) ((D.P e).eval t)
  zero : ∀ u v, choice false r = u → choice true r = v → (D.Q u v).eval t = 0

def raw (R : Realization K b d) : Data :=
  ⟨fun e ↦ if e then oddAxis b else evenAxis b,edge K,R.w,root R.ref.stable⟩

theorem raw_valid (R : Realization K b d) (hz : d.chart.zero = false) (ht : d.chart.top = false) :
    (raw R).Valid := by
  have hn := R.degree9 ht
  have hp := R.ref.inner_pos
  have hw (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ 8) : 0 < R.w i := by
    rcases hi.eq_or_lt with rfl|hi'
    · exact R.first_pos hz
    exact R.w_pos (by cases R.phase.origin <;> simp <;> omega) (by omega)
  refine ⟨?_,?_,?_,fun e u ↦ (edge_degree R.ref.stable e u).le,?_,edge_zero R.ref.stable,
    width_nonneg K,fun e t he ↦ width_pos R.ref e he,full_sheet R.ref,
    hw,?_,root_pos R.ref.stable,root_eval R.ref.stable,Shift.level_order R.ref.stable,
    band_order R.ref.stable R.ref,?_,?_,?_⟩
  · rintro (_|_)
    · exact evenAxis_degree_le R.ref.degree
    exact oddAxis_degree_le R.ref.degree
  · intro e
    cases e <;> norm_num [raw,coeff_evenAxis,coeff_oddAxis]
    · exact hp.2
    exact R.positive_top ht
  · intro e
    cases e <;> simp only [raw,Bool.false_eq_true,if_false,if_true,← coeff_zero_eq_eval_zero,
      coeff_evenAxis,coeff_oddAxis,pow_zero,one_mul]
    · exact R.positive_zero hz
    exact hp.1
  · intro e u
    have hh := edge_lead R.ref.stable e u
    rw [leadingCoeff,edge_degree R.ref.stable] at hh
    exact hh
  · intro e i hi hm he
    cases e
    · exact Shift.even_zero R i (by omega) he
    exact Shift.odd_zero R i hi (by omega) he
  · intro i j hi hj hk
    exact R.w_lt hi hj (by omega)
  · intro e u k i hi hm he hl
    exact R.weak_before e u k hi (by omega) hl (Shift.opposite R e i hi (by omega) he)
  intro e u k i hi hm he hl
  exact R.weak_after e u k hl (by omega) (Shift.opposite R e i hi (by omega) he)

def rawPin (ht : d.chart.top = false) (a : Mark R r up) : Pin (raw R) r up where
  t := a.x
  pos := a.pos
  left i hi hj := a.left i hi hj
  right i hi hj := a.right i hi (by rw [R.degree9 ht]; omega)
  before := a.before
  after := a.after
  sign := by
    intro e
    cases e
    · exact a.sign false
    exact Shift.odd_sign a
  zero := a.zero

end
end SPR.N9.Normal

