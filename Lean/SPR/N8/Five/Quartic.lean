import SPR.N8.Five.Location

/-!
# Root coordinates for the comparison of the residual constant term
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

/-- Four simple roots located by sign tests. -/
structure Coordinates {B : Data} {I : Interp B} (P : Project I) where
  f : ℝ
  g : ℝ
  k : ℝ
  n : ℝ
  pf : 0 < f
  ft : f < B.τ
  tg : B.τ < g
  gb : g ≤ I.β
  ok : I.Ω ≤ k
  kn : k < n
  eq : ∀ t, P.W t = (t-f)*(t-g)*(t-k)*(t-n)

theorem Project.coords {B : Data} {I : Interp B} (P : Project I) :
    Nonempty (Coordinates P) := by
  obtain ⟨f,pf,ft,hf⟩ := P.form.down B.τp P.zero P.tau
  obtain ⟨g,tg,gc,hg⟩ := P.form.root B.τc P.tau P.first
  obtain ⟨k,jk,kl,hk⟩ := P.form.down B.jl P.third P.last
  have gk := gc.trans (B.cd.trans (B.dj.trans jk))
  have fg := ft.trans tg
  obtain ⟨Q,hq,he⟩ := Form.three (n := 1) P.form hf hg hk fg gk
  have hl := P.last
  rw [he] at hl
  have hq' := neg_of_mul_neg_right hl (mul_pos (mul_pos
    (sub_pos.mpr (fg.trans (gk.trans kl))) (sub_pos.mpr (gk.trans kl))) (sub_pos.mpr kl)).le
  rw [hq.affine] at hq'
  refine ⟨⟨f,g,k,-Q 0,pf,ft,tg,P.earlier tg gc hg,P.later jk kl hk,by linarith,?_⟩⟩
  intro t
  rw [he,hq.affine,one_mul,sub_neg_eq_add]

end
end SPR.N8.Five
