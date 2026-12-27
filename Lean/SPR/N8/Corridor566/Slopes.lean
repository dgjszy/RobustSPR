import SPR.N8.Corridor566.Compare
import SPR.N8.Corridor566.Same
import SPR.N8.Fourth.Contact

/-!
# Logarithmic slopes at the two simple selected positions
-/

namespace SPR.N8.Corridor566

noncomputable section

open Fourth

private theorem linear {t a : ℝ} (he : t ≠ a) : Rate t (fun x => x-a) (1/(t-a)) := by
  unfold Rate
  rw [mul_one_div, div_self (sub_ne_zero.mpr he)]
  exact (hasDerivAt_id' _).sub_const _

namespace Scene

variable (D : Scene)

theorem P_slope {t e : ℝ} (hb : D.b < t) (hm : t < D.m)
    (he : Rate t D.L e) :
    Rate t D.P (2*(1/(t-D.a)+1/(t-D.b)+1/(t-D.m))+e) :=
  (((linear (D.ab.trans hb).ne').mul (linear hb.ne')).mul (linear hm.ne)).square.mul he

theorem X_slope :
    Rate D.x D.X (1/(D.x-D.r)+1/(D.x-D.s)+1/(D.x-D.h)+1/(D.x-D.l)) :=
  (((Rate.linear (D.rw.trans D.wx).ne').mul (Rate.linear D.sx.ne')).mul
    (Rate.linear D.xh.ne)).mul (Rate.linear D.xl.ne)

theorem T_slope :
    Rate 1 D.T (1/(D.τ+1)+(1/(1-D.c)+1/(1-D.d)+1/(1-D.j))) := by
  have he : Rate 1 (fun t => D.τ+t) (1/(D.τ+1)) := by
    unfold Rate
    rw [mul_one_div, div_self (add_pos D.τp zero_lt_one).ne']
    exact (hasDerivAt_id' _).const_add _
  exact he.mul (((Rate.linear D.cw.ne').mul (Rate.linear D.wd.ne)).mul (Rate.linear D.wj.ne))

namespace Valid

variable {D : Scene} (V : D.Valid)
include V

theorem L_slope {t : ℝ} (ht : 0 < t) (hp : t < D.p) :
    ∃ e, Rate t D.L e ∧ -(2/(D.p-t)) < e ∧ e < 2/(D.τ+t) := by
  obtain ⟨e, he, h₁, h₂⟩ := V.smooth _ ht hp
  have hl := V.radius _ ht.le hp
  refine ⟨e/D.L t, ?_, ?_, ?_⟩
  · unfold Rate
    rwa [mul_div_cancel₀ _ hl.ne']
  · rw [← neg_div, div_lt_div_iff₀ (sub_pos.mpr hp) hl]
    linarith only [h₁]
  · rw [div_lt_div_iff₀ hl (add_pos D.τp ht)]
    linarith only [h₂]

end Valid
end Scene

end
end SPR.N8.Corridor566
