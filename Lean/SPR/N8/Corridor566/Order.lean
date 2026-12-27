import Mathlib.Tactic

/-!
# Translated positions in units of the cell two contact
-/

namespace SPR.N8.Corridor566

noncomputable section

/-- The contacts in the first cell are a,b. The contact in cell five
is m. Write k,n for the last two lower odd roots and Y,O for the
last two lower even roots. The old origin is at -τ, the first lower
even root at -α. No translation of the original box is required. -/
structure Order where
  τ : ℝ
  α : ℝ
  r : ℝ
  a : ℝ
  ρ : ℝ
  η : ℝ
  b : ℝ
  c : ℝ
  ξ : ℝ
  π : ℝ
  i : ℝ
  A : ℝ
  v : ℝ
  d : ℝ
  x : ℝ
  k : ℝ
  Y : ℝ
  γ : ℝ
  n : ℝ
  m : ℝ
  j : ℝ
  p : ℝ
  B : ℝ
  δ : ℝ
  q : ℝ
  l : ℝ
  s : ℝ
  h : ℝ
  O : ℝ
  αp : 0 < α
  ατ : α < τ
  rp : 0 < r
  ra : r < a
  aρ : a < ρ
  ρη : ρ < η
  ηb : η < b
  bc : b < c
  cw : c < 1
  wξ : 1 < ξ
  ξπ : ξ < π
  πi : π < i
  iA : i < A
  Av : A < v
  vd : v < d
  dx : d < x
  xk : x < k
  kY : k < Y
  Yγ : Y < γ
  γn : γ < n
  nm : n < m
  mj : m < j
  jp : j < p
  pB : p < B
  Bδ : B < δ
  δq : δ < q
  ql : q < l
  ws : 1 < s
  sv : s < v
  kh : k < h
  hn : h < n
  ξs : ξ ≤ s
  sA : s ≤ A
  δO : δ < O

namespace Order

variable (D : Order)

theorem ap : 0 < D.a := D.rp.trans D.ra
theorem ep : 0 < D.η := D.ap.trans (D.aρ.trans D.ρη)
theorem bp : 0 < D.b := D.ep.trans D.ηb
theorem cp : 0 < D.c := D.bp.trans D.bc
theorem ηw : D.η < 1 := D.ηb.trans (D.bc.trans D.cw)
theorem kn : D.k < D.n := D.kh.trans D.hn
theorem aw : D.a < 1 := D.aρ.trans (D.ρη.trans D.ηw)
theorem bw : D.b < 1 := D.bc.trans D.cw
theorem wπ' : 1 < D.π := D.wξ.trans D.ξπ
theorem wi : 1 < D.i := D.wπ'.trans D.πi
theorem wv : 1 < D.v := D.ws.trans D.sv
theorem wx : 1 < D.x := D.wv.trans (D.vd.trans D.dx)
theorem wp : 1 < D.p := D.wx.trans (D.xk.trans (D.kn.trans (D.nm.trans (D.mj.trans D.jp))))

end Order

end
end SPR.N8.Corridor566
