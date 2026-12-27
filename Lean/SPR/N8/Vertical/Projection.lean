import SPR.N8.Horizontal.Coordinates
import SPR.N8.Vertical.Layout
import SPR.N8.Horizontal.Frame

/-!
# Matching the ordinary physical layout with the projective frame

The coordinate labels specify exactly one common scaling. The middle
normalization is at the second weak even root.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section


open Horizontal (chi mid chi_lt chi_pos chi_one chi_late mid_pos mid_lt Frame)

/-- The last weak root fills both unused outer coordinates of Frame.
Only the three odd factors and the variable t are read below.
The change of coordinates, stated by values at the relevant roots. -/
structure Projection (A : Layout) (F : Frame) : Prop where
  a : chi A.c A.d A.a = F.A
  b : chi A.c A.d A.b = F.B
  u : F.s * chi A.c A.d A.u = -(F.u*F.k)
  v : F.s * chi A.c A.d A.v = -(F.v*F.k)
  w : F.s * chi A.c A.d A.w = F.f
  y : F.s * chi A.c A.d A.y = F.h
  i : chi A.c A.d A.i = F.I
  s : F.s * chi A.c A.d A.s = -F.k
  h : F.s * chi A.c A.d A.h = 1
  j : chi A.c A.d A.j = F.L
  α : chi A.c A.d A.α = F.P
  β : F.s * chi A.c A.d A.β = -(F.a*F.k)
  g : F.s * chi A.c A.d A.g = F.r
  O : A.c/A.d = F.O

theorem project (A : Layout) : ∃ F, Projection A F := by
  let C := chi A.c A.d
  let M := mid A.c A.d
  let s := 1/C A.h
  let k := s*M A.s
  have hd := A.cp.trans A.cd
  have hh : 0 < C A.h := zero_lt_one.trans (chi_one A.cd A.dh)
  have hs := one_div_pos.mpr hh
  have hm : 0 < M A.s := mid_pos (A.cv.trans A.vs) A.sd
  have hr := A.ia.trans A.ac
  have hy := A.yj
  have hb := A.uβ
  have hx : C 0 = A.c/A.d := by simp [C,chi]
  have hv : C A.i < A.c/A.d := hx ▸ chi_lt A.ip hr A.cd
  have H : s*C A.h = 1 := one_div_mul_cancel hh.ne'
  let F : Frame :=
    ⟨C A.b,C A.α,C A.a,C A.i,A.c/A.d,C A.j,C A.j,s,k,M A.u/M A.s,
      M A.β/M A.s,M A.v/M A.s,s*C A.y,s*C A.g,s*C A.w,chi_pos A.bc A.cd,
      chi_lt A.αb A.bc A.cd,chi_lt A.aα A.αc A.cd,chi_lt A.ia A.ac A.cd,hv,
      (div_lt_one hd).mpr A.cd,chi_one A.cd (A.dy.trans hy),
      chi_one A.cd (A.dy.trans A.yj),hs,mul_pos hs hm,
      div_pos (mid_pos A.cu A.ud) hm,
      (div_lt_div_iff_of_pos_right hm).mpr (mid_lt A.cu hb A.βd),
      (div_lt_div_iff_of_pos_right hm).mpr (mid_lt A.cβ A.βv A.vd),
      (div_lt_one hm).mpr (mid_lt A.cv A.vs A.sd),
      mul_lt_mul_of_pos_left (chi_late A.cd A.dy hy) hs,
      mul_lt_mul_of_pos_left (chi_late A.cd A.dy A.yj) hs,
      mul_lt_mul_of_pos_left (chi_late A.cd A.dg A.gy) hs,
      mul_lt_mul_of_pos_left (chi_late A.cd A.dw A.wg) hs,
      (mul_lt_mul_of_pos_left (chi_late A.cd A.dh A.hw) hs).trans_eq H⟩
  have he (t : ℝ) : s*C t = -(M t/M A.s*k) := by
    unfold k
    field_simp
    simp [M,C,mid]
  exact ⟨F,⟨rfl,rfl,he _,he _,rfl,rfl,rfl,by simp [F,k,M,mid],H,
    rfl,rfl,he _,rfl,rfl⟩⟩

end
end SPR.N8.Vertical

