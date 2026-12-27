import SPR.N9.FreeBounds.Split
import SPR.N9.FreeBounds.Opening

/-!
# Every true chart survives the first block of guards
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

structure First (f : FreeCalc.Range) (t : FreeUnit.Chart) : Prop extends Base f t where
  a : val f.a < t.a
  A : t.a < val f.A
  Au : val f.A ≤ 3 / 4
  D : t.D ≤ val f.D
  Du : val f.D ≤ 1
  i : val f.i ≤ t.i
  I : t.i ≤ val f.I
  ip : 0 < val f.i

variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range}

theorem first (h : Fits v t) : First (narrow v) t := by
  have r := base h
  have ha : val (narrow v).a < t.a := hi_strict h.a (a_floor r.r h.d)
  have hA := a_ceiling h r
  have hu : val (narrow v).A ≤ 3 / 4 := (left _ _).trans ((left _ _).trans h.Au)
  have hi : t.i = 1 - t.a := by linarith only [t.a_eq]
  refine ⟨r,ha,hA,hu,?_,?_,?_,?_,?_⟩
  · exact upper_lo (upper_lo h.D (D_tail h)) (upper_lo (D_room r.w) (D_first r.r hA.le))
  · exact (left _ _).trans ((left _ _).trans h.Du)
  · exact (diff_lower unit.le hA.le (by linarith only [t.a_eq,t.ip])).trans_eq hi.symm
  · exact hi.trans_le (diff_upper unit.ge ha.le)
  · exact subp (by rw [unit]; linarith only [hu])

theorem pass_first (h : Fits v t) (r : First f t) : passRange v f = true := by
  simp only [passRange,Bool.and_eq_true,and_assoc]
  refine ⟨strict' r.t0 (t.ts.trans_le h.S),fit r.t0 r.T,fit r.m r.M,?_,
    strict' r.w ?_,strict (h.a.trans t.head) r.W,fit h.d r.D,strict r.a r.A.le,fit r.r r.R⟩
  · exact below_one ((addL r.m h.b).trans_lt (t.mb.trans t.Co))
  · rw [three_eq]
    linarith only [t.w_limit]

theorem First.k (r : First f t) : val f.k ≤ t.k :=
  (addL unit.le r.r).trans_eq t.k_eq.symm
theorem First.K (r : First f t) : t.k ≤ val f.K :=
  t.k_eq.trans_le (addU unit.ge r.R)
theorem First.n (r : First f t) : val f.n ≤ t.n :=
  (addL unit.le r.e).trans_eq t.n_eq.symm
theorem First.N (r : First f t) : t.n ≤ val f.N :=
  t.n_eq.trans_le (addU unit.ge r.E)


end SPR.N9.FreeBounds
end
