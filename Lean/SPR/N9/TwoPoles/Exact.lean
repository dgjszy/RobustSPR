import SPR.N9.TwoPoles.Cap

/-!
# Removing the two relaxations in the harmonic threshold
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

open Shared44

theorem ry : C.r < C.y := C.rc.trans (C.cd.trans (C.dx.trans C.xy))
theorem rj : C.r < C.j := C.ry.trans (C.yh.trans C.hj)
theorem rs : C.r < C.s := C.rc.trans (C.cw.trans C.ws)

theorem exact_cap {L : Twin.Pair} (h : C.Fact L) :
    let z := cap C.board.G.y C.board.G.j
    z * L.val C.r ≤ (z+1)*(C.s-C.r)*(L.m-C.r) := by
  let z := cap C.board.G.y C.board.G.j
  have h₀ := C.sharp_cap h
  have hp := C.Lpos h
  change z + (z-1)*((C.s-C.r)*(L.m-C.s)/L.val C.s) ≤ (C.s-C.r)^2/L.val C.s at h₀
  field_simp at h₀
  change z*L.val C.r ≤ (z+1)*_*_
  unfold Twin.Pair.val Twin.quad at *
  linarith only [h₀]

private theorem transport {a b c d R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h₁ : a * c = R * (1 + a)) (h₂ : b * d = R * (1 + b)) :
    R*(1+cap a b)*(1/c + 1/d) = 2*cap a b := by
  have he : R/c = a/(1+a) := by
    rw [div_eq_div_iff hc.ne' (by positivity)]
    exact h₁.symm
  have hf : R/d = b/(1+b) := by
    rw [div_eq_div_iff hd.ne' (by positivity)]
    exact h₂.symm
  rw [mul_right_comm,mul_add R,mul_one_div,mul_one_div,he,hf,cap]
  field_simp
  ring

theorem strong_harmonic {L : Twin.Pair} (h : C.Fact L) :
    L.val C.r * (1/(C.y-C.r)+1/(C.j-C.r)) ≤ 2*(L.m-C.r) := by
  let z := cap C.board.G.y C.board.G.j
  have hy := sub_pos.mpr C.ry
  have hj := sub_pos.mpr C.rj
  have he : (C.s-C.r)*(1+z)*(1/(C.y-C.r)+1/(C.j-C.r)) = 2*z := by
    apply transport C.board.G.yp C.board.G.jp hy hj
    · have hv : C.board.G.y * (C.y-C.s) = C.s-C.r := C.board.y
      linarith only [hv]
    · have hv : C.board.G.j * (C.j-C.s) = C.s-C.r := C.board.j
      linarith only [hv]
  apply le_of_mul_le_mul_left _ (cap_pos C.board.G.jp C.board.G.yp)
  have hv := C.exact_cap h
  change z*_ ≤ (z+1)*_*_ at hv
  change z*_ ≤ z*_
  linear_combination (1/(C.y-C.r)+1/(C.j-C.r))*hv + (L.m-C.r)*he

end
end SPR.N9.Pole44.Chart
