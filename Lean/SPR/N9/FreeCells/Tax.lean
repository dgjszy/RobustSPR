import SPR.N9.FreeBounds.Second
import SPR.N9.FreeCalc.Axes

/-!
# One upper bound on the sum controls each of the two roots
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

/-- Common upper bound for the sum of the first even distances. -/
def taxCap (v : State) (f : FreeCalc.Range) (p : Gaps) :=
  stop (mulU p.Beta p.G) (hi v.x ((f.i - p.Beta) / 2))
    (lo (2 * (f.I - p.beta) / 3 + 1) (f.I - p.beta - v.x))

theorem tax_cap (h : Fits v t) (r : First f t) (u : Second p t) :
    t.ρ + t.f ≤ val (taxCap v f p) := by
  have hp := t.ξπ.trans (lt_add_of_pos_right _ t.fp)
  have hy := diff_lower r.i u.Beta (by linarith only [t.βξ,t.ξp] : t.β ≤ t.i)
  have hz := diff_upper r.I u.beta
  have hh : val ((f.i - p.Beta) / 2) ≤ t.π + t.f := by
    refine (cut_down 2 _).trans ?_
    norm_num only [Nat.cast_ofNat]
    linarith only [hy,t.price_roots.2.2.2]
  refine safe (upper_lo ?_ ?_) (t.prod_bound.le.trans
    (prod_upper u.Beta u.G t.G_pos.le)) (lower_hi (h.x.trans hp.le) hh)
    (add_pos t.ρp t.fp).le
  · refine le_trans ?_ (cutU 3 _ (by decide))
    rw [twice]
    norm_num only [Nat.cast_ofNat]
    linarith only [hz,t.price_roots.2.1]
  · exact (by linarith only [t.even_eq,t.ξπ] : t.ρ + t.f ≤ t.i - t.β - t.ξ).trans
      (diff_upper hz h.x)

theorem rho_cap (h : Fits v t) (r : First f t) (u : Second p t) :
    t.ρ ≤ val (axes v f p).rho := by
  refine upper_lo ((le_add_of_nonneg_right t.fp.le).trans (tax_cap h r u))
    (le_trans ?_ (cutU 2 _ (by decide)))
  norm_num only [Nat.cast_ofNat]
  linarith only [diff_upper r.I u.beta,t.price_roots.1]

theorem pi_min (h : Fits v t) (r : First f t) (u : Second p t) :
    val (axes v f p).pi ≤ t.π := by
  have hy := diff_lower r.i u.Beta (by linarith only [t.βξ,t.ξp] : t.β ≤ t.i)
  refine lower_hi (h.x.trans t.ξπ.le) (lower_hi ((cut_down 3 _).trans ?_)
    (sub_clamp (t.cp.trans t.cπ).le hy (tax_cap h r u) ?_))
  · norm_num only [Nat.cast_ofNat]
    linarith only [hy,t.price_roots.2.2.1]
  · linarith only [t.even_eq]


end SPR.N9.FreeCells
end
