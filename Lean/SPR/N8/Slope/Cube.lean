import SPR.N8.Slope.Mixed

/-!
# The half-open unit cube times two positive rays
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue Certificate.Degree

namespace Mixed

def unit : Span := ⟨0,1,1⟩
def cube : Region := ⟨unit,unit,unit,unit⟩

def points (v z : ℝ) (i : ℕ) := if i = 3 then v else z

def test (e : Expr) := Radix.check 5 (project cube e).num

theorem sound {e : Expr} (he : test e = true)
    {h u t v z : ℝ} (hp : 0 ≤ h) (h1 : h < 1) (up : 0 ≤ u) (u1 : u < 1)
    (tp : 0 ≤ t) (t1 : t < 1) (vp : 0 ≤ v) (zp : 0 ≤ z) :
    0 ≤ value (old ⟨h,u,t,0⟩ (points v z)) e := by
  let x : Input := ⟨h,u,t,0⟩
  let y := points v z
  let w := new cube x y
  have hx : Inside cube x := by
    simp [Inside,x,cube,Span.Has,unit,hp,h1,up,u1,tp,t1]
  have hw (i : ℕ) : 0 ≤ w i := by
    unfold w new ext
    split
    · exact preimage_nonneg hx i
    · unfold y points
      split <;> assumption
  have hf (i : ℕ) : 0 < value w (unit.bot i) := by
    simp [unit,Span.bot,value]
    linarith only [hw i]
  have hh : 0 < weight cube w (project cube e).deg :=
    mul_pos (mul_pos (mul_pos (pow_pos (hf _) _) (pow_pos (hf _) _))
      (pow_pos (hf _) _)) (pow_pos (hf _) _)
  have hr := Radix.sound (e := (project cube e).num) (n := 5) he w hw
  change 0 ≤ value (new cube x y) _ at hr
  rw [project_spec y hx] at hr
  exact nonneg_of_mul_nonneg_left hr hh

end Mixed

end
end SPR.N8.Slope
