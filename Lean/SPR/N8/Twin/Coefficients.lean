import SPR.N8.Twin.Leading
import SPR.N8.Twin.Factor

/-!
# Subleading coefficient of the two quartic pairs and two squares
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

def Pair.pol (A : Pair) : ℝ[X] := X^2-C (2*A.m)*X+C A.p

theorem Pair.eval (A : Pair) (t : ℝ) : A.pol.eval t = A.val t := by
  simp [pol,val,quad]

theorem Pair.leading (A : Pair) : Top A.pol 1 1 (-2 * A.m) := Top.quad _ _

theorem coefficient {S : ℝ[X]} (A B : Pair) (u v : ℝ)
    (he : ∀ t, S.eval t = S.coeff 8 * A.val t * B.val t * (v - t) ^ 2 * (u - t) ^ 2) :
    S.coeff 7 = -2 * S.coeff 8 * (A.m + B.m + u + v) := by
  let T := A.pol*B.pol*((X-C v)^2*(X-C u)^2)
  have ht := ((A.leading.mul B.leading).mul ((Top.double v).mul (Top.double u))).scale (S.coeff 8)
  have h : S = C (S.coeff 8)*T := by
    apply Polynomial.funext
    intro t
    simp only [T,eval_mul,eval_C,Pair.eval,eval_pow,eval_sub,eval_X,he]
    ring
  have hh := ht.next
  change (C (S.coeff 8)*T).coeff 7 = _ at hh
  conv_lhs => rw [h]
  rw [hh]
  ring

theorem width_coeff {S Q E : ℝ[X]} {p r s h l : ℝ}
    (hw : E.natDegree ≤ 4)
    (he : ∀ t, Q.eval t + p * ((r - t) * (s - t) * (h - t) * (l - t)) * E.eval t = S.eval t) :
    Q.coeff 8 + p * E.coeff 4 = S.coeff 8 ∧
    Q.coeff 7 + p * (E.coeff 3 - (r + s + h + l) * E.coeff 4) = S.coeff 7 := by
  let F : ℝ[X] := (X-C r)*(X-C s)*((X-C h)*(X-C l))
  have hF : Top F 3 1 (-(r+s+h+l)) := by
    have hh := ((Top.linear r).mul (Top.linear s)).mul ((Top.linear h).mul (Top.linear l))
    convert hh using 1 <;> ring
  have hE : Top E 3 (E.coeff 4) (E.coeff 3) := ⟨hw,rfl,rfl⟩
  have ht := (hF.mul hE).scale p
  have hs : Q+C p*(F*E) = S := by
    apply Polynomial.funext
    intro t
    simp only [F,eval_add,eval_mul,eval_C,eval_sub,eval_X,← he]
    ring
  have h₁ := congrArg (fun R : ℝ[X] => R.coeff 8) hs
  have h₂ := congrArg (fun R : ℝ[X] => R.coeff 7) hs
  simp only [coeff_add] at h₁ h₂
  exact ⟨by linarith only [ht.lead,h₁],by linarith only [ht.next,h₂]⟩

end
end SPR.N8.Twin
