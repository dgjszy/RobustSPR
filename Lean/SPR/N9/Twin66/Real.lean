import SPR.N9.Twin66.Quotient
import SPR.N9.Chord66.Lower

/-!
# Two bounds from the same normalized chart
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

namespace Marked
variable (A : Marked L) (B : Quotient L)

theorem physical :
    A.window.upperSheet B.q (L.E * (X-C L.r) * (X-C L.s)) L.l = L.D.Q true true := by
  apply Polynomial.funext
  intro t
  rw [Window.upperSheet,Window.base,eval_add,eval_mul]
  change (((X-C L.u)^2*(X-C L.v)^2).eval t) * B.q.eval t + _ = _
  rw [← mul_pow,← eval_mul,← B.poly,Frame.Q,L.row,L.row]
  simp only [eval_mul,eval_sub,eval_X,eval_C,Frame.E,Data.W,Frame.X₀,window]
  ring

private theorem slope_zero {t : ℝ} (hp : 0 < t) (h : (L.D.Q true true).eval t = 0) :
    (L.D.Q true true).derivative.eval t = 0 := by
  obtain ⟨p,he⟩ := square_dvd (L.ok.sheet true true) hp h
  simp [he,derivative_mul,derivative_X_sub_C_sq]

def bar := B.q.eval L.v/L.v - (A.m-L.v)^2 *
    (1 + L.W.coeff 4 + B.q.eval 0/(L.v*(A.m*L.p)^2))

theorem upper :
    A.bar B ≤ (L.l-L.v)*(L.p-L.h)*
      ((L.h-L.r)*(L.h-L.s)*L.E.eval L.h/(L.h*(L.h-L.u)^2*(L.h-L.v))) ∧
    (0 ≤ A.bar B → 7*(L.h-L.v) < 5) := by
  have he : Width L.E :=
    ⟨(natDegree_sub_le ..).trans (max_le (L.ok.edge false true) (L.ok.edge false false)),
      L.ok.widths false,L.ok.pos false⟩
  have hm := A.pin.zero true true (by decide) (by decide)
  have hp := L.right.zero true true (by decide) (by decide)
  have hr := (L.rc.trans (L.cs.trans L.su)).le
  have h := A.window.bound hr L.sv.le (A.last.trans_lt L.pl).le he B.valid.degree (by
    dsimp only
    rw [A.physical B,A.first,A.last]
    exact ⟨hm,slope_zero A.pin.pos hm,hp,slope_zero L.pp hp⟩)
  rw [Window.bar,A.first,A.last,B.top] at h
  change B.q.eval L.v/L.v - (A.m-L.v)^2*(L.p-L.v)^2*
    (1 + L.W.coeff 4 + B.q.eval 0/(L.v*(A.m*L.p)^2)) ≤ _ ∧ _ at h
  simpa only [show A.window.v = L.v from rfl,A.unit,one_pow,mul_one,div_one] using! h

end Marked

end
end SPR.N9.Twin66
