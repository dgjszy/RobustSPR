import SPR.N8.Bounds445.Split

/-!
# Protecting the two integer divisors during contraction
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445


structure Range (b : Cell) : Prop where
  i : 0 < b.i
  w : b.w < unit

namespace Range

variable {b : Cell}

theorem order (h : 0 < b.i) : Range b.order := by
  have hu : b.A ≤ unit := Nat.sub_le _ _
  have ht : 2 < unit := by decide
  have hw : b.A/2+1 < unit := by omega
  exact ⟨h.trans_le (le_max_left _ _),lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) hw⟩

theorem ratios (h : Range b) : Range b.ratios := ⟨h.i,h.w⟩
theorem times (h : Range b) : Range b.times := ⟨h.i,h.w⟩
theorem first (h : Range b) : Range b.first := ⟨h.i,h.w⟩

private theorem updateThird (h : Range b) (c f cost wide q : ℕ) :
    Range { b with
      w := min b.B (min (min b.w c) (high b.B f))
      f := f
      cost := cost
      wide := wide
      Q := q } :=
  ⟨h.i,lt_of_le_of_lt ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))) h.w⟩

theorem third (h : Range b) : Range b.third :=
  h.updateThird (cap (high b.A b.fee) (down b.rho b.rate+b.fee))
    b.fHi b.total (if b.alpha == 0 || b.mu == 0 then 0 else b.wideHi) b.qTop

private theorem updateChord (h : Range b) (nZ nR nL nQ nn nN nm : ℕ) :
    Range { b with Z := nZ, R := nR, L := nL, Q := nQ, n := nn, N := nN, m := nm } :=
  ⟨h.i,h.w⟩

theorem chord (h : Range b) : Range b.chord :=
  h.updateChord
    b.zTop
    b.rTop
    b.lTop
    b.qCut
    (max b.n b.j)
    (min b.N b.M)
    (max (max b.m b.n) (quot b.dg (unit+b.dg)))

private theorem updateProject (h : Range b) (nn nN nM nu nU nx nv : ℕ) :
    Range { b with n := nn, N := nN, M := nM, u := nu, U := nU, x := nx, v := nv } :=
  ⟨h.i,h.w⟩

theorem project (h : Range b) : Range b.project :=
  h.updateProject
    (max b.n (quot b.uTop b.X))
    b.Ntop
    b.Mtop
    b.uTop
    b.uHi
    (max b.x (quot b.uTop b.Ntop))
    b.vLo

private theorem updateTerminal (h : Range b) (nv nV nX nx nM nl : ℕ) :
    Range { b with v := nv, V := nV, X := nX, x := nx, M := nM, l := nl } :=
  ⟨h.i,h.w⟩

theorem terminal (h : Range b) : Range b.terminal :=
  h.updateTerminal
    (max b.v (sqL b.u))
    b.vTop
    b.xTop
    (max b.x b.rise)
    (min b.M b.peak)
    (max b.l b.ridge)

private theorem updateWindows (h : Range b) (nK nX nl : ℕ) :
    Range { b with K := nK, X := nX, l := nl } :=
  ⟨h.i,h.w⟩

theorem windows (h : Range b) : Range b.windows :=
  h.updateWindows
    (Cell.atPoints b.kUpper min b.K)
    (Cell.atPoints b.xUpper min b.X)
    (Cell.atPoints b.lLower max b.l)


theorem pass (h : 0 < b.i) : Range b.pass.windows :=
  (order h).ratios.times.first.third.chord.project.terminal.windows

theorem left (hi : 0 < b.i) (a : ℕ) : 0 < (b.left a).i := by
  rcases a with _|_|_|_|_|_|a <;> exact hi

theorem right {P : Profile} (h : Fits P b) (hi : 0 < b.i) (a : ℕ) : 0 < (b.right a).i := by
  rcases a with _|_|_|_|_|_|a
  · have he := h.i.ok h.I
    change 0 < (b.i+b.I)/2
    omega
  all_goals exact hi

end Range

end
end SPR.N8.Bounds445
