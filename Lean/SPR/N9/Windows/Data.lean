import SPR.N8.Infinity.Physical
import SPR.N9.Tangent.Origin

/-!
# Common data for two nonic endpoint words

The weak cubics and two pairs of true quartics have their actual
scales. Only the layout is shared with octic infinity realizations.
-/

namespace SPR.N9.Windows

open Polynomial SPR.N8.Infinity Ratio

noncomputable section

/-- After cancellation of the common origin, the pairing is a sum of
two cubic times quartic products. Either choice can be varied separately. -/
structure Data where
  G : ℝ[X]
  B : ℝ[X]
  A : Bool → ℝ[X]
  T : Bool → ℝ[X]

namespace Data

variable (D : Data)

def sheet (j k : Bool) := D.G * D.A j + D.B * D.T k

def first := D.A true - D.A false
def second := D.T true - D.T false

/-- Conditions on the spectra that do not depend on the marked contacts. -/
structure Valid : Prop where
  g : D.G.natDegree ≤ 3
  b : D.B.natDegree ≤ 3
  a : ∀ j, (D.A j).natDegree ≤ 4
  t : ∀ i, (D.T i).natDegree ≤ 4
  nonneg : ∀ j k x, 0 < x → 0 ≤ (D.sheet j k).eval x
  d : ∀ i, 0 ≤ D.first.coeff i
  e : ∀ i, 0 ≤ D.second.coeff i
  pos : ∀ v, 0 < v → 0 < D.first.eval v

/-- All information supplied by the particular positions. -/
structure Fits (L : Layout) : Prop where
  g₁ : D.G.eval L.i = 0
  g₂ : D.G.eval L.v = 0
  g₃ : D.G.eval L.ρ = 0
  b₁ : D.B.eval L.p = 0
  b₂ : D.B.eval L.q = 0
  b₃ : D.B.eval L.τ = 0
  gf : 0 < D.G.eval L.f
  bf : 0 < D.B.eval L.f
  l : (D.T false).eval L.l = 0
  m : (D.T false).eval L.m = 0
  r : (D.T false).eval L.r = 0
  k : (D.T false).eval L.k = 0
  ta : 0 < (D.T false).eval L.a
  tp : 0 < (D.T true).eval L.p
  tq : 0 < (D.T true).eval L.q
  za : (D.sheet false false).eval L.a = 0
  zb : (D.sheet true false).eval L.b = 0
  zc : (D.sheet true false).eval L.c = 0
  zf : (D.sheet false false).eval L.f = 0
  zs : (D.sheet false false).eval L.s = 0

variable {D : Data} {L : Layout}

theorem Valid.spectrum (h : D.Valid) (j k : Bool) : Sheet (D.sheet j k) 7 :=
  ⟨natDegree_add_le_of_degree_le (natDegree_mul_le.trans (add_le_add h.g (h.a j)))
    (natDegree_mul_le.trans (add_le_add h.b (h.t k))),
    extend_nonneg _ (h.nonneg j k)⟩

theorem Valid.first (h : D.Valid) : D.first.natDegree ≤ 4 :=
  natDegree_sub_le_of_le (h.a _) (h.a _)

theorem Valid.second (h : D.Valid) : D.second.natDegree ≤ 4 :=
  natDegree_sub_le_of_le (h.t _) (h.t _)

theorem Fits.one (f : D.Fits L) (h : D.Valid) : Three D.G L.i L.v L.ρ :=
  Three.of_roots h.g L.iv (L.vq.trans L.qf) ((L.fr.trans L.rs).trans L.sr)
    f.g₁ f.g₂ f.g₃ f.gf

theorem Fits.two (f : D.Fits L) (h : D.Valid) : Three D.B L.p L.q L.τ :=
  Three.of_roots h.b (L.pv.trans L.vq) L.qf
    (((L.fr.trans L.rs).trans L.sr).trans L.rt) f.b₁ f.b₂ f.b₃ f.bf

theorem Fits.four (f : D.Fits L) (h : D.Valid) :
    SPR.N8.Middle.Four (D.T false) L.l L.m L.r L.k :=
  ⟨h.t _,L.la.trans (L.ai.trans (L.ib.trans L.bm)),
    L.mc.trans (L.cp.trans (L.pv.trans (L.vq.trans (L.qf.trans L.fr)))),
    L.rs.trans (L.sr.trans L.rk),f.l,f.m,f.r,f.k⟩

end Data
end
end SPR.N9.Windows
