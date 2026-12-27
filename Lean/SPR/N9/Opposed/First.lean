import SPR.N9.Opposed.Powers

/-!
# The two value equations normalized by the same positive reading
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


open Relay

theorem pay_u : L.S.eval L.u = -(L.u*L.T.eval L.u*L.D₁.eval L.u) := by
  have h := L.Qzero
  rw [L.QS,eval_add,eval_mul,eval_mul,eval_X] at h
  exact eq_neg_of_add_eq_zero_left h

theorem pay_v : L.S.eval L.v = -(L.v*L.T.eval L.v*L.D₁.eval L.v) := by
  have h := L.Qend
  rw [L.QS,eval_add,eval_mul,eval_mul,eval_X] at h
  exact eq_neg_of_add_eq_zero_left h

theorem s_pos : 0 < L.S.eval L.v := by
  rw [L.pay_v]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg L.vpos
    (L.early₂.sign true)) (L.ok.pos true _ L.vpos))

theorem k_pos : 0 < L.K.eval L.v := by
  rw [L.KQ,eval_add,L.Qend,zero_add,eval_mul]
  exact mul_pos (L.early₂.sign false) (L.ok.pos false _ L.vpos)

theorem s_change {g : ℝ} (hs : Form L.S L.τ L.x L.y L.w g) :
    L.S.eval L.u = L.S.eval L.v *
      (((1-L.left L.τ)*(1+L.right L.x)*(1+L.right L.y)*(1+L.right L.w))^2*
        (1-L.left (-g))) := by
  have h₈ := L.lread ((neg_neg_of_pos hs.pos).trans L.upos)
  rw [sub_neg_eq_add,sub_neg_eq_add] at h₈
  have hp : (quad L.τ L.x L.y L.w).eval L.u =
      (quad L.τ L.x L.y L.w).eval L.v *
        ((1-L.left L.τ)*(1+L.right L.x)*(1+L.right L.y)*(1+L.right L.w)) := by
    simp only [quad,eval_mul,eval_sub,eval_X,eval_C]
    rw [L.lread L.τu,L.rread L.vx,L.rread L.vy,L.rread L.vw]
    simp only [mul_left_comm,mul_assoc]
  rw [hs.identity]
  simp only [eval_mul,eval_pow,eval_add,eval_X,eval_C,hp,h₈,mul_pow]
  simp only [mul_comm,mul_left_comm,mul_assoc]

theorem t_change : L.T.eval L.u = L.T.eval L.v *
    ((1-L.left L.c)*(1+L.right L.d)*(1+L.right L.j)*(1+L.right L.z)) := by
  rw [L.ok.weak_eval true,L.ok.weak_eval true]
  change _ * ((L.u-L.c)*(L.u-L.d)*(L.u-L.j)*(L.u-L.z)) =
    _ * ((L.v-L.c)*(L.v-L.d)*(L.v-L.j)*(L.v-L.z)) * _
  rw [L.lread L.cu,L.rread L.vd,L.rread L.vj,L.rread L.vz]
  ac_rfl

theorem first_value {m : Weights} {g t : ℝ} (hs : Form L.S L.τ L.x L.y L.w g)
    (ho : L.Offer m t) :
    ((1-L.left L.τ)*(1+L.right L.x)*(1+L.right L.y)*(1+L.right L.w))^2*
        (1-L.left (-g)) =
    (1-L.left 0)*(1-L.left L.c)*(1+L.right L.d)*(1+L.right L.j)*(1+L.right L.z)*
      ((1-t)*(1+L.right L.o)*((1+L.right L.x)*(1+L.right L.y))) := by
  apply mul_left_cancel₀ L.s_pos.ne'
  have hl : L.u = L.v*(1-L.left 0) := by simpa using L.lread L.upos
  rw [←L.s_change hs,L.pay_u,L.pay_v,L.t_change,ho.identity,hl,neg_mul]
  congr 1
  ac_rfl

end Layout

end
end SPR.N9.Opposed

