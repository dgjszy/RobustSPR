import SPR.N9.Adjacent.Width
import SPR.N9.FourValues.Slice

/-!
# Transferring all six width readings to each positive lobe

The source of each reading is a single physical contact. Every choice of
the other endpoint gives a strict comparison at every different point
where the corresponding weak block is positive.
-/
namespace SPR.N9
noncomputable section
open Polynomial Shift FourValues

namespace Adjacent
variable {D : Data} {rev : Bool}

/-- Upper spectrum before paying for the width on axis e. -/
def upper (D : Data) (e b : Bool) := if e then D.Q b true else D.Q true b

def Bound (D : Data) (e : Bool) (a : Jet) : Prop :=
  ∀ t, 0 < t → t ≠ a.x → 0 < (D.P e).eval t → ∀ (p : ℕ) (b : Bool),
    (D.P e).eval t * cost (t/a.x) a.y (a.x*a.d) p < (upper D e b).eval t

theorem transfer (h : D.Valid) (hm : MonicChart D rev) (e : Bool)
    {x : ℝ} (hx : 0 < x) : Bound D e (Jet.atPoly (D.W e) x) := by
  intro t ht hn hp p b
  have hw := width (h.widths e)
    (hm.lengths e 1 (by decide) (Or.inr (by cases rev <;> decide)))
    (hm.lengths e 3 (by decide) (Or.inr (by cases rev <;> decide))) hx ht hn p
  refine (mul_lt_mul_of_pos_left hw hp).trans_le ?_
  cases e
  · have hs := (h.sheet false b).nonneg t ht.le
    simp only [upper,Bool.false_eq_true,if_false,Data.W,Data.Q,eval_add,eval_mul,eval_sub] at *
    linarith only [hs]
  · have hs := (h.sheet b false).nonneg t ht.le
    simp only [upper,if_true,Data.W,Data.Q,eval_add,eval_mul,eval_sub] at *
    linarith only [hs]

end Adjacent

namespace SixValues.Rows
open Adjacent
variable {D : Data} (R : Rows D)

def Transfers : Prop :=
  Bound D false R.jw ∧ Bound D false R.jv ∧ Bound D false R.jq ∧
  Bound D true R.firstF ∧ Bound D true R.fifthF ∧ Bound D true R.sixthF

theorem transfers {rev : Bool} (hm : MonicChart D rev) : R.Transfers := by
  unfold Transfers
  rw [R.read_w,R.read_v,R.read_q,R.read_first,R.read_fifth,R.read_sixth]
  exact ⟨transfer R.ok hm false R.fourth.pos,transfer R.ok hm false R.fifth.pos,
    transfer R.ok hm false R.last.pos,transfer R.ok hm true R.first.pos,
    transfer R.ok hm true R.fifth.pos,transfer R.ok hm true R.sixth.pos⟩

end SixValues.Rows
end
end SPR.N9
