import SPR.N8.Five.Data
import SPR.N8.Five.Signs

/-!
# Evaluating the unique line through the two odd readings
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

/-- The interpolant is minus this affine function times the common quadratic V. -/
structure Line (B : Data) where
  f : ℝ → ℝ
  w : ℝ
  form : Form 1 w f
  u : f B.u*B.V B.u = B.D.eval B.u
  v : f B.v*B.V B.v = B.D.eval B.v

namespace Data

variable (B : Data)

theorem Vearly {t : ℝ} (ht : t < B.x) : 0 < B.V t :=
  mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans B.xy))

theorem Vlate {t : ℝ} (ht : B.y < t) : 0 < B.V t :=
  mul_pos (sub_pos.mpr (B.xy.trans ht)) (sub_pos.mpr ht)

theorem Uearly {t : ℝ} (ht : t < B.u) : 0 < B.U t :=
  mul_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans B.uv))

theorem Ulate {t : ℝ} (ht : B.v < t) : 0 < B.U t :=
  mul_pos (sub_pos.mpr (B.uv.trans ht)) (sub_pos.mpr ht)

theorem Vform : Form 2 1 B.V := by
  simpa only [one_mul,Layout.V] using! (Form.linear B.x).mul (Form.linear B.y)

theorem Uform : Form 2 1 B.U := by
  simpa only [one_mul,Layout.U] using! (Form.linear B.u).mul (Form.linear B.v)

theorem line : Nonempty (Line B) := by
  let c := B.D.eval B.u/B.V B.u
  let w := (B.D.eval B.v/B.V B.v-c)/(B.v-B.u)
  refine ⟨⟨fun t => w*(t-B.u)+c,w,?_,?_,?_⟩⟩
  · have hc : Form 1 0 (fun _ => c) := ⟨C c,by simp, by simp,by simp⟩
    simpa using ((Form.linear B.u).times w).add hc
  · simp only [sub_self,mul_zero,zero_add]
    exact div_mul_cancel₀ _ (B.Vearly B.ux).ne'
  · dsimp only [w]
    rw [div_mul_cancel₀ _ (sub_pos.mpr B.uv).ne',sub_add_cancel,
      div_mul_cancel₀ _ (B.Vearly B.vx).ne']

end Data

end
end SPR.N8.Five
