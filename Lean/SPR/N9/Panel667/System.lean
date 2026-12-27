import SPR.N9.Pole667.Read

/-!
# The normalized real problem, allowing identical clipped heights
-/
namespace SPR.N9.LastSeven
noncomputable section

open Face

structure Panel where
  a : ℝ
  b : ℝ
  c : ℝ
  x : ℝ
  p : ℝ
  r : ℝ
  u : ℝ
  R : ℝ
  J : ℝ
  T : ℝ
  cp : 0 < c
  cb : c < b
  ba : b ≤ a
  au : a < 1
  x0 : 0 < x
  xp : x < p
  pr : p < r
  ru : r < u
  ur : u < R
  jp : 1 < J
  lower : (3/7+3/4*(1+u))*u*(1-a) < a*(1+u)^2
  pole : J*u < a*(R+r+b)
  left : u+r-p < R
  width : (u-p)*(u+J) < (1-b)*(1-b+J-1)
  right : (u-r)*(1-b+r+J) < (1-b)*(1-b+J-1)
  eq : T+1 = (1+x)*(1+R)
  first : r*(T-r)*((x+a)*(x+b)*(u-x)) < x*(T-x)*((r+a)*(r+b)*(u-r))
  second : b < a → r*(T-r)*((a-c)*(u+c)*(p+c)) <
    c*(T+c+p+b)*((r+a)*(r+b)*(u-r))

def Face.panel (M : Face) : Panel where
  a := M.a₁
  b := M.b₂
  c := M.c₁
  x := M.x₁
  p := M.p₁
  r := M.r₁
  u := M.u₁
  R := M.bulk
  J := M.J₁
  T := M.pole-1
  cp := M.cp₁
  cb := M.cb₂
  ba := M.ba₂
  au := M.au₁
  x0 := M.xp₁
  xp := M.xpδ
  pr := M.pr₁
  ru := M.ru₁
  ur := M.bulk_gt
  jp := M.Jp
  lower := M.min_height
  pole := M.bulk_second
  left := M.bulk_first
  width := M.edge_bounds.2.1
  right := M.edge_bounds.2.2
  eq := (sub_add_cancel _ _).trans M.bulk_eq
  first := M.score_one
  second := M.score_two

end
end SPR.N9.LastSeven
