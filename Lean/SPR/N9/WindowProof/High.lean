import SPR.N9.WindowProof.Joint

/-!
# Simultaneous correctness of the high - root phase

The same A raises both the mass estimate and the lower bound for B.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}

structure Higher (u : WindowCalc.High) (v : Data9) : Prop where
  m : val u.m ≤ v.μ
  a : val u.a ≤ v.a
  F : val u.F ≤ v.F
  n : val u.n ≤ v.n
  B : val u.B ≤ v.B

theorem nextN_le (f : Ready c v) (w : Valid s v) (h : Laws v)
    {a A : ℕ} (ha : val a ≤ v.a) (e : Charged v A) :
    val (newN c s a A) ≤ v.n := by
  have hd : 0 < v.K - v.H := by linarith only [HR h,v.Rp]
  have hu : val (hi (hi a c.r) (A + c.r - c.E)) ≤ v.K - v.H := by
    refine lower_hi (lower_hi ?_ ?_) (clip hd.le ?_)
    · linarith only [ha,h.high.reach,v.IK]
    · linarith only [f.r,HR h]
    unfold Charged at e
    rw [sum]
    linarith only [e,v.IK,v.ηe,f.r,f.E]
  apply lower_hi w.n
  apply n_of
  apply (addL f.y.le (prod_lower hu f.x.le)).trans_eq
  rw [← v.Hx]
  ring

theorem higher (f : Ready c v) (w : Valid s v) (h : Laws v) : Higher (high c s) v := by
  have hm := gain_le f h w
  have ha := lowA_le f h w hm
  have he := charge f h w ha
  have ht := fee_le f w h he
  exact ⟨hm,ha,ht,nextN_le f w h ha he,lower_hi (bill_le f ht hm)
    (second_le f ht hm (charge_le h he))⟩

theorem Higher.price {u : WindowCalc.High} (hu : Higher u v) : val u.price ≤ v.θ := by
  apply le_trans (cut_down _ _)
  rw [mul_comm u.m,times,LowWindow.Chart.θ]
  push_cast
  linarith only [hu.m]

end SPR.N9.WindowProof
end
