import SPR.N9.Residues.Denom
import SPR.N9.Residues.Split

/-!
# Costs of both ordinary widths and of the four common root products
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem width (e : Bool) {t : ℝ} (ht : 0 < t) : Cost (L.D.W e) t 0 := by
  have hd : (L.D.W e).natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (L.ok.edge e true) (L.ok.edge e false))
  have hp := L.ok.pos e t ht
  have he := (Tilt.Jet.limit (L.ok.widths e) hd ht hp).1
  exact ⟨hp,(le_div_iff₀ hp).mp he⟩

theorem bξ : L.b < L.ξ := L.bu.trans L.uξ
theorem bA : L.b < L.A := L.bξ.trans (L.ξs.trans L.sA)
theorem bB : L.b < L.B := L.bA.trans (L.Av.trans (L.vd.trans (L.df.trans L.fB)))
theorem bγ : L.b < L.γ := L.bB.trans (L.ok.bands true false false true 1 2 (by decide))
theorem bδ : L.b < L.δ := L.bγ.trans (L.γj.trans L.jδ)
theorem bh : L.b < L.h := L.bB.trans (L.Bk.trans (L.kg.trans L.gh))

def feeF (t : ℝ) := rate t L.π + rate t L.γ + rate t L.δ
def feeH (t : ℝ) := rate t L.B + rate t L.L₃ + rate t L.o
def feeX (t : ℝ) := rate t L.s + rate t L.h + rate t L.l
def feeC (t : ℝ) := rate t L.c + rate t L.d + rate t L.j + rate t L.z

theorem costF {t : ℝ} (ht : t ≤ L.b) : Cost L.lowF t (-L.feeF t) := by
  have he := (((Cost.const t (L.ok.top false true)).mul (Cost.ahead
    (ht.trans_lt (L.bξ.trans L.ξπ)))).mul (Cost.ahead (ht.trans_lt L.bγ))).mul
    (Cost.ahead (ht.trans_lt L.bδ))
  apply he.weaken
  unfold feeF
  linarith

theorem costH {t : ℝ} (ht : t ≤ L.b) : Cost L.lowH t (-L.feeH t) := by
  have he := (((Cost.const t (L.ok.top true false)).mul (Cost.ahead
    (ht.trans_lt L.bB))).mul (Cost.ahead (ht.trans_lt (L.bγ.trans L.γL₃)))).mul
    (Cost.ahead (ht.trans_lt (L.bδ.trans (L.δy.trans (L.yl.trans
      (L.lm.trans (L.mn.trans (L.nW₄.trans L.W₄o))))))))
  apply he.weaken
  unfold feeH
  linarith

theorem costX {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    Cost L.lowX t (1 / t - L.feeX t) := by
  have hw := L.ra.trans_le ht.1
  have he := ((((Cost.const t (L.ok.lead false)).mul (Cost.behind hw)).mul (Cost.ahead
    (ht.2.trans_lt (L.bξ.trans L.ξs)))).mul (Cost.ahead (ht.2.trans_lt L.bh))).mul
    (Cost.ahead (ht.2.trans_lt (L.bδ.trans (L.δy.trans L.yl))))
  apply he.weaken
  unfold feeX
  linarith only [one_div_le_one_div_of_le (sub_pos.mpr hw) (sub_le_self t L.rp.le)]

theorem costC {t : ℝ} (ht : t ≤ L.b) : Cost L.lowC t (-L.feeC t) := by
  have he := ((((Cost.const t (L.ok.lead true)).mul (Cost.ahead (ht.trans_lt L.bc))).mul
    (Cost.ahead (ht.trans_lt (L.bA.trans (L.Av.trans L.vd))))).mul
    (Cost.ahead (ht.trans_lt (L.bγ.trans L.γj)))).mul
    (Cost.ahead (ht.trans_lt ((show L.b < L.q from L.slot_right 13).trans L.qz)))
  apply he.weaken
  unfold feeC
  linarith

end Row
end
end SPR.N9.Residues
