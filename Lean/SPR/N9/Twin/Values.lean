import SPR.N9.Twin.Limit
import SPR.N9.Twin.Field
import SPR.N9.Ratio.Log

/-!
# Common monotonicity for the two logarithmic tests
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost

def firstForm (P : Panel) (f : ℝ → ℝ) :=
  f (-P.δ) - f (-P.β) + (f P.C - f P.σ) + (f P.D - f 1)
def lastForm (P : Panel) (f : ℝ → ℝ) :=
  f 0 - f P.H + 3 * f 0 - f P.σ + (f (-P.δ) - f (-P.β)) + 2 * (f P.D - f 1)

variable {S T : Segment}
namespace Nest
variable (N : Nest S T)
include N

theorem pay (P : Panel) (hs : S.y < P.D) (hh : P.H < S.x) :
    firstForm P S.val ≤ firstForm P T.val ∧ lastForm P S.val ≤ lastForm P T.val := by
  have hl := N.compare (neg_le_neg P.db.le) (.inl (neg_nonpos.mpr P.dp.le))
  have hu := N.compare (P.sx.trans (P.xu.trans P.uc)).le (.inr P.s1.le)
  have hd := N.inside P.d1.le P.df.le le_rfl (.inr hs)
  have he := N.inside P.hp.le le_rfl P.h1.le (.inl hh)
  unfold firstForm lastForm
  exact ⟨add_le_add (add_le_add hl hu) hd,by linarith only [hl,hd,he,N.zero,N.large P.s1.le]⟩
end Nest

namespace Segment
def change (S : Segment) (r : ℝ) := Real.log (S.y - r) - Real.log (S.x - r)
theorem left (S : Segment) (P : Panel) :
    firstForm P S.val = firstForm P S.change / S.length := by
  simp only [firstForm,val,change,sub_div,add_div]
theorem right (S : Segment) (P : Panel) :
    lastForm P S.val = lastForm P S.change / S.length := by
  simp only [lastForm,val,change,sub_div,add_div,mul_div_assoc]
end Segment

def outer (P : Panel) : Segment := ⟨P.G,P.F,P.gp,P.gb.trans P.bf,P.f1⟩
theorem raw_out (P : Panel) (x : ℝ) : (outer P).change x = -line P x := by
  change Real.log (P.F - x) - Real.log (P.G - x) = -(_ - _)
  rw [neg_sub]

theorem two {P : Panel} (h : Rise P) :
    0 < firstForm P (outer P).change ∧ 0 < lastForm P (outer P).change := by
  have hh := h.third
  have hp : 0 < phi P := h.first
  have hf := P.gb.trans P.bf
  have hb : P.F < P.C := P.f1.trans P.c1
  have hc : line P P.b < line P P.C := by
    have ht := Ratio.step_right hf hb P.cb
    unfold line chord
    unfold Ratio.step Ratio.changeLog at ht
    linarith only [ht]
  unfold high low phi at hh
  have hz : line P 0 = Real.log P.G - Real.log P.F := by simp [line,chord]
  unfold phi at hp
  simp only [firstForm,lastForm,raw_out]
  constructor
  · linarith only [hp]
  linarith only [hh,hz,hc]

end
end SPR.N9.Twin
