import SPR.N9.Bands.Slot

/-!
# Comparison polynomials in the original squared frequency

`block b true` includes the frequency square. The polynomial `side`
covers the two even and two odd comparisons by exchanging channels.
The symmetric comparison `joint` treats both root families at once.
The possible common origin factor is kept throughout.
-/

namespace SPR.N9.Bands

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound

noncomputable section

variable {K : Box 9} {b : ℝ[X]}

/-- The physical coefficient of one endpoint in the cleared pairing. -/
def block (b : ℝ[X]) (odd : Bool) : ℝ[X] :=
  if odd then X * oddAxis b else evenAxis b

def face (K : Box 9) (b : ℝ[X]) (odd u v : Bool) : ℝ[X] :=
  block b odd * edge K odd u + block b (!odd) * edge K (!odd) v

def edgeSum (K : Box 9) (odd : Bool) := edge K odd false + edge K odd true

def pair (K : Box 9) (odd : Bool) := edge K odd false * edge K odd true

/-- When `odd = false` this is the comparison T with fixed odd choice `v`.
When `odd = true` it is U with fixed even choice `v`. -/
def side (K : Box 9) (b : ℝ[X]) (odd v : Bool) : ℝ[X] :=
  block b odd * pair K odd + block b (!odd) * edge K (!odd) v * edgeSum K odd

/-- The symmetric comparison L. -/
def joint (K : Box 9) (b : ℝ[X]) : ℝ[X] :=
  block b false * pair K false * edgeSum K true +
    block b true * pair K true * edgeSum K false

theorem side_ordered (K : Box 9) (b : ℝ[X]) (odd u v : Bool) :
    side K b odd v = block b odd * edge K odd u * edge K odd (!u) +
      block b (!odd) * edge K (!odd) v * (edge K odd u + edge K odd (!u)) := by
  cases u <;> simp only [side,pair,edgeSum,Bool.not_true,Bool.not_false] <;> ring

theorem joint_ordered (K : Box 9) (b : ℝ[X]) (odd u v : Bool) :
    joint K b = block b odd * edge K odd u * edge K odd (!u) *
        (edge K (!odd) v + edge K (!odd) (!v)) +
      block b (!odd) * edge K (!odd) v * edge K (!odd) (!v) *
        (edge K odd u + edge K odd (!u)) := by
  cases odd <;> cases u <;> cases v <;>
    simp only [joint,pair,edgeSum,Bool.not_true,Bool.not_false] <;> ring

/-- The actual corner for one ordered pair of channel choices. -/
def member (K : Box 9) (odd u v : Bool) :=
  if odd then corner K v u else corner K u v

theorem member_mem (K : Box 9) (odd u v : Bool) : K.Contains (member K odd u v) := by
  cases odd <;> exact corner_mem _ _ _

theorem face_real (K : Box 9) (b : ℝ[X]) (odd u v : Bool) (w : ℝ) :
    (face K b odd u v).eval (w ^ 2) = Segment.pairing (member K odd u v) b w := by
  cases odd <;>
    simp only [face,block,member,pairing_axes,eval_add,eval_mul,eval_X,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,corner_even,corner_odd]
  ring

theorem block_ne (odd : Bool) {w : ℝ} (hw : 0 < w)
    (he : (evenAxis b).eval (w ^ 2) ≠ 0) (ho : (oddAxis b).eval (w ^ 2) ≠ 0) :
    (block b odd).eval (w ^ 2) ≠ 0 := by
  cases odd
  · exact he
  · change (X * oddAxis b).eval _ ≠ 0
    rw [eval_mul,eval_X]
    exact mul_ne_zero (by positivity) ho

/-- At either endpoint root the opposite term of the pairing is strictly
positive. Equality would force a zero reference axis at a contact. -/
theorem cross_pos (h : Reference K b) (odd u v : Bool) (i : Fin 4) :
    let x := root h.stable odd u i
    0 < (block b (!odd)).eval x * (edge K (!odd) v).eval x := by
  let x := root h.stable odd u i
  have hx : 0 < x := root_pos _ _ _ _
  let w := Real.sqrt x
  have hw : 0 < w := Real.sqrt_pos.mpr hx
  have ha := member_mem K odd u v
  have he : (block b (!odd)).eval x * (edge K (!odd) v).eval x =
      Segment.pairing (member K odd u v) b w := by
    rw [← face_real,show w ^ 2 = x from Real.sq_sqrt hx.le,face,eval_add,eval_mul,eval_mul]
    rw [show (edge K odd u).eval x = 0 from root_eval _ _ _ _,mul_zero,zero_add]
  refine lt_of_le_of_ne (he.symm ▸ pairing_nonneg (h.stable _ ha) (h.weak _ ha) w) ?_
  intro hz
  obtain ⟨hE,hO⟩ := h.axes_ne ha hw.ne' (he.symm.trans hz.symm)
  have hn := block_ne (!odd) hw hE hO
  rw [show w ^ 2 = x from Real.sq_sqrt hx.le] at hn
  exact mul_ne_zero hn (cross_sign h.stable odd u v i).ne hz.symm

end
end SPR.N9.Bands

