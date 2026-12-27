import SPR.N9.Limit.Interlace
import SPR.N9.Limit.Weights
import SPR.N9.Normal.Data

/-!
# Static limiting data with no continuous-path or simple-contact assumption
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- Everything needed after the positive chart is reduced to the lower-constant face.
In particular no regularity or absence of further zeroes is assumed. The root lists
and all four spectra refer to the same polynomial data. -/
structure Model (d : Pattern) where
  D : Normal.Data
  G : ℝ[X]
  t : Fin 10 → ℝ
  height : Fin 10 → ℝ
  mass : Fin 10 → ℝ
  pos : d.chart = .positive
  initialCell : d.cell 0 = 0
  deg : ∀ e, (D.P e).natDegree ≤ 4
  lead : ∀ e, 0 < (D.P e).coeff 4
  start : ∀ e, 0 < (D.P e).eval 0
  edge : ∀ e v, (D.A e v).natDegree ≤ 4
  top : ∀ e v, 0 < (D.A e v).coeff 4
  monic : ∀ v, (D.A true v).coeff 4 = 1
  low : D.A false false = X * G
  cubic : G.natDegree ≤ 3
  Gpos : 0 < G.coeff 3
  widths : ∀ e k, 0 ≤ (D.W e).coeff k
  margin : ∀ e k, 2 * k + e.toNat < 9 → 0 < (D.W e).coeff k
  z0 : D.z false false 0 = 0
  order : ∀ e k, D.z e (early k) k < D.z e (!early k) k
  bands : ∀ e v f m i j, level e i < level f j → D.z e v i < D.z f m j
  root : ∀ e v k, (D.A e v).eval (D.z e v k) = 0
  wp : ∀ i, 1 ≤ i → i ≤ 8 → 0 < D.w i
  wm : ∀ i j, 1 ≤ i → i < j → j ≤ 8 → D.w i < D.w j
  weak : ∀ e k, (D.P e).eval (D.w (level e k)) = 0
  xBetween : ∀ v i, D.w (level false i) < D.z true v i ∧
    ∀ j, j < i → D.z true v j < D.w (level false i)
  cBetween : ∀ v i, D.z false v i < D.w (level true i) ∧
    ∀ j, i < j → D.w (level true i) < D.z false v j
  nonneg : ∀ v m x, 0 ≤ x → 0 ≤ (D.Q v m).eval x
  divided : ∀ m x, 0 ≤ x → 0 ≤ (D.P false * G + D.P true * D.A true m).eval x
  init : 0 ≤ t 0
  strict : StrictMono t
  left : ∀ i : Fin 10, ∀ k, 1 ≤ k → k ≤ d.cell i → D.w k < t i
  right : ∀ i : Fin 10, ∀ k, d.cell i < k → k ≤ 8 → t i < D.w k
  before : ∀ i : Fin 10, 0 < t i → ∀ e k, d.source i < level e k →
    t i < D.z e (choice e (d.cell i)) k
  after : ∀ i : Fin 10, 0 < t i → ∀ e k, level e k ≤ d.source i →
    D.z e (choice e (d.cell i)) k < t i
  sign : ∀ i : Fin 10, ∀ e, Signed (!(choice e (d.cell i))) ((D.P e).eval (t i))
  contact : ∀ i : Fin 10, (D.Q (choice false (d.cell i)) (choice true (d.cell i))).eval (t i) = 0
  lower : ∀ i : Fin 10, choice false (d.cell i) = false →
    (D.P false * G + D.P true * D.A true (choice true (d.cell i))).eval (t i) = 0
  alternating : ∀ i : Fin 10, 0 < (-1 : ℝ) ^ i.val * height i
  rowF : ∀ i : Fin 10, (if choice false (d.cell i) then (D.A false true).eval (t i)
    else G.eval (t i)) = -height i * (D.P true).eval (t i)
  rowH : ∀ i : Fin 10, (if choice false (d.cell i) then t i else 1) *
    (D.A true (choice true (d.cell i))).eval (t i) = height i * (D.P false).eval (t i)
  mass_pos : ∀ i, 0 < mass i
  balance : ∀ p q : ℝ[X], p.natDegree ≤ 4 → q.natDegree ≤ 4 →
    ∑ i, mass i * (height i * (D.P false * q - D.P true * p).eval (t i)) = 0

namespace Run

variable (u : Run K b)

/-- Package a singular limit as a purely algebraic model. -/
def model (h : u.Wide) (hw : ∀ j, K.lower j < K.upper j) : Model u.d where
  D := ⟨u.P,u.A,u.w,u.z⟩
  G := u.G
  t := u.t
  height := u.height
  mass := u.mass
  pos := u.positive
  initialCell := h.1
  deg := u.degree
  lead := u.wlead h
  start := u.wstart h
  edge := u.axis_degree
  top := u.lead
  monic := u.odd_monic
  low := u.fact
  cubic := u.g_degree
  Gpos := u.G_top
  widths := u.nonnegative
  margin := u.positive_width hw
  z0 := u.z_zero
  order := u.band
  bands e v f m i j hl := sub_lt_sub_right (Shift.level_order u.Jstable e v f m i j hl) _
  root := u.z_eval
  wp _ := u.wp h
  wm _ _ := u.wm h
  weak := u.wzero h
  xBetween := u.between_X h
  cBetween := u.between_C h
  nonneg := u.nonneg_S
  divided := u.lower_nonneg
  init := u.nonneg 0
  strict := u.strictMono
  left i _ := u.left h i
  right i _ := u.right h i
  before _ hi := u.before hi
  after _ hi := u.after hi
  sign i e := by
    cases e
    · exact u.X_sign i
    exact u.C_sign i
  contact := u.tight
  lower _ he := u.lower_tight he
  alternating := u.alternate
  rowF := u.row_F
  rowH i := by
    change (if u.ec i then u.t i else 1) * u.H₀ i = u.height i * u.X₀ i
    rw [← u.row_H,entryH]
    split <;> simp
  mass_pos := u.mass_pos
  balance p q hp hq := by
    have he := u.balance hp hq
    simp_rw [u.reading] at he
    exact he

end Run
end
end SPR.N9.Limit

