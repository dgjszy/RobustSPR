import SPR.N9.PairWidth.End

/-!
# Calculus for one positive endpoint, without a logarithm
-/
namespace SPR.N9.Terminal
noncomputable section

open SecPair

structure Cost (F : Jet) (a : ℝ) : Prop where
  pos : 0 < val F true
  le : dot F true ≤ val F true * a

def Exact (F : Jet) (a : ℝ) := dot F true = val F true * a

theorem Exact.mul {F G : Jet} {a b : ℝ} (h : Exact F a) (k : Exact G b) :
    Exact (F*G) (a+b) := by
  unfold Exact at *
  rw [dot_mul,h,k,val_mul]
  ring

namespace Cost
variable {F G : Jet} {a b : ℝ}

theorem mul (h : Cost F a) (k : Cost G b) : Cost (F*G) (a+b) := by
  refine ⟨mul_pos h.pos k.pos,?_⟩
  rw [dot_mul,val_mul]
  linarith only [mul_le_mul_of_nonneg_right h.le k.pos.le,
    mul_le_mul_of_nonneg_left k.le h.pos.le]

theorem add (h : Cost F a) (k : Cost G a) : Cost (F+G) a :=
  ⟨add_pos h.pos k.pos,by rw [dot_add,val_add,add_mul]; exact add_le_add h.le k.le⟩

theorem raise (h : Cost F a) (hab : a ≤ b) : Cost F b :=
  ⟨h.pos,h.le.trans (mul_le_mul_of_nonneg_left hab h.pos.le)⟩

theorem compare (h : Cost F a) (he : Exact F b) : b ≤ a :=
  le_of_mul_le_mul_left ((show val F true*b = dot F true from Eq.symm he).trans_le h.le) h.pos

theorem scale (h : Cost F a) {x : ℝ} (hx : 0 < x) : Cost (const x*F) a := by
  refine ⟨mul_pos hx h.pos,?_⟩
  rw [dot_mul,val_mul,val_const,dot_const,zero_mul,add_zero,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.le hx.le

theorem width {B : Span} {D : Polynomial ℝ} (hd : PairWidth.PositiveCoeffs D)
    {n : ℕ} (hn : D.natDegree ≤ n) (hq : 0 < B.q) (hv : 0 < D.eval B.q) :
    Cost (PairWidth.jet B D) (n*(B.q)⁻¹) := by
  have he := PairWidth.reads B true D
  refine ⟨he.1.symm ▸ hv,?_⟩
  rw [he.1,he.2,Span.high,← div_eq_mul_inv,← mul_div_assoc,le_div_iff₀ hq]
  rw [mul_comm,mul_comm _ (n:ℝ)]
  exact PairWidth.rate hd hn hq

end Cost

end
end SPR.N9.Terminal
