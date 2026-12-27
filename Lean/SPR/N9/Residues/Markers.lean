import SPR.N9.Residues.RootPos

/-!
# The seven additional signs follow just from the ordered bands
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem at_zero : 0 < L.compare.eval 0 := by
  simp only [compare,eval_add,eval_mul,P,Q,Data.Q,eval_X,zero_mul,add_zero]
  exact add_pos (mul_pos (mul_pos (L.ok.initial _ _) (L.ok.initial _ _))
    (mul_pos (L.ok.start _) (L.ok.initial _ _))) (mul_pos
    (mul_pos (L.ok.initial _ _) (L.ok.initial _ _)) (mul_pos (L.ok.start _) (L.ok.initial _ _)))

theorem at_ρ : L.compare.eval L.ρ < 0 := by
  have h₀ : L.F₁.eval L.ρ = 0 := L.ok.root false true 0
  have hF := L.ok.second false false (x := L.ρ) (L.ok.order false 0)
    (L.ok.bands false true false false 0 1 (by decide))
  have hH := L.ok.first true false (x := L.ρ)
    (L.ok.bands false true true false 0 0 (by decide))
  have hI := L.ok.first true true (x := L.ρ)
    (L.ok.bands false true true true 0 0 (by decide))
  simp only [compare,eval_add,eval_mul,h₀,zero_mul,add_zero]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hF hI)
    (L.at_even true false 0 hH.ne')

theorem at_ξ : 0 < L.compare.eval L.ξ := by
  have h₀ : L.H₁.eval L.ξ = 0 := L.ok.root true true 0
  have hF := L.ok.second false false (x := L.ξ)
    (L.ok.bands false false true true 0 0 (by decide))
    (L.ok.bands true true false false 0 1 (by decide))
  have hG := L.ok.second false true (x := L.ξ)
    (L.ok.bands false true true true 0 0 (by decide))
    (L.ok.bands true true false true 0 1 (by decide))
  have hH := L.ok.second true false (x := L.ξ) (L.ok.order true 0)
    (L.ok.bands true true true false 0 1 (by decide))
  simp only [compare,eval_add,eval_mul,h₀,zero_mul,mul_zero,zero_add]
  exact mul_pos (mul_pos_of_neg_of_neg hG hH)
    (L.at_odd false true 0 hF.ne)

theorem at_i : L.compare.eval L.i < 0 := by
  have h₀ : L.F.eval L.i = 0 := L.ok.root false false 1
  have hG := L.ok.third false true (x := L.i) (L.ok.order false 1)
    (L.ok.bands false false false true 1 2 (by decide))
  have hH := L.ok.second true false (x := L.i)
    (L.ok.bands true false false false 0 1 (by decide))
    (L.ok.bands false false true false 1 1 (by decide))
  have hI := L.ok.second true true (x := L.i)
    (L.ok.bands true true false false 0 1 (by decide))
    (L.ok.bands false false true true 1 1 (by decide))
  simp only [compare,eval_add,eval_mul,h₀,zero_mul,zero_add]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hG hH)
    (L.at_even false true 1 hI.ne)

theorem at_B : 0 < L.compare.eval L.B := by
  have h₀ : L.H.eval L.B = 0 := L.ok.root true false 1
  have hF := L.ok.third false false (x := L.B)
    (L.ok.bands false false true false 1 1 (by decide))
    (L.ok.bands true false false false 1 2 (by decide))
  have hG := L.ok.third false true (x := L.B)
    (L.ok.bands false true true false 1 1 (by decide))
    (L.ok.bands true false false true 1 2 (by decide))
  have hI := L.ok.third true true (x := L.B) (L.ok.order true 1)
    (L.ok.bands true false true true 1 2 (by decide))
  simp only [compare,eval_add,eval_mul,h₀,zero_mul,mul_zero,add_zero]
  exact mul_pos (mul_pos hF hI)
    (L.at_odd true false 1 hG.ne')

theorem at_γ : L.compare.eval L.γ < 0 := by
  have h₀ : L.F₁.eval L.γ = 0 := L.ok.root false true 2
  have hF := L.fourth false false (t := L.γ) (L.ok.order false 2)
    (L.ok.bands false true false false 2 3 (by decide))
  have hH := L.ok.third true false (x := L.γ)
    (L.ok.bands true false false true 1 2 (by decide))
    (L.ok.bands false true true false 2 2 (by decide))
  have hI := L.ok.third true true (x := L.γ)
    (L.ok.bands true true false true 1 2 (by decide))
    (L.ok.bands false true true true 2 2 (by decide))
  simp only [compare,eval_add,eval_mul,h₀,zero_mul,add_zero]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hF hI)
    (L.at_even true false 2 hH.ne')

theorem at_N : 0 < L.compare.eval L.N := by
  have h₀ : L.H₁.eval L.N = 0 := L.ok.root true true 2
  have hF := L.fourth false false (t := L.N)
    (L.ok.bands false false true true 2 2 (by decide))
    (L.ok.bands true true false false 2 3 (by decide))
  have hG := L.fourth false true (t := L.N)
    (L.ok.bands false true true true 2 2 (by decide))
    (L.ok.bands true true false true 2 3 (by decide))
  have hH := L.fourth true false (t := L.N) (L.ok.order true 2)
    (L.ok.bands true true true false 2 3 (by decide))
  simp only [compare,eval_add,eval_mul,h₀,zero_mul,mul_zero,zero_add]
  exact mul_pos (mul_pos_of_neg_of_neg hG hH)
    (L.at_odd false true 2 hF.ne)

theorem at_n : L.compare.eval L.n < 0 := by
  have h₀ : L.F.eval L.n = 0 := L.ok.root false false 3
  have hG := L.last false true (t := L.n) (L.ok.order false 3)
  have hH := L.fourth true false (t := L.n)
    (L.ok.bands true false false false 2 3 (by decide))
    (L.ok.bands false false true false 3 3 (by decide))
  have hI := L.fourth true true (t := L.n)
    (L.ok.bands true true false false 2 3 (by decide))
    (L.ok.bands false false true true 3 3 (by decide))
  simp only [compare,eval_add,eval_mul,h₀,zero_mul,zero_add]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hG hH)
    (L.at_even false true 3 hI.ne)
end Row
end
end SPR.N9.Residues
