import SPR.N9.Pencil.Products

/-!
# The true odd quartics have identical leading coefficient
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Node
variable (n : Node M)

theorem eps :
    (frame M).eps n.x = n.B (H M).i * n.B (H M).α / (n.B (H M).π * n.B (H M).ρ) := by
  have hy : (frame M).S.y = (H M).π / k M := (tracks M).sy
  have hz : (frame M).S.z = (H M).ρ / k M := (tracks M).sz
  have hw : (frame M).S.w = (H M).α / k M := by
    change (H M).i/k M * ((H M).α/(H M).i) = _
    field_simp [(H M).ip.ne']
  have he (v : ℝ) : v / k M * n.x = v / n.T := by
    rw [x]
    field_simp [(H M).kp.ne']
  rw [Frame.eps,hy,hz,hw,show (frame M).S.x = (H M).i/k M from rfl,he,he,he,he]
  rfl

theorem eps_pos : 0 < (frame M).eps n.x := by
  have h := n.hi
  have h₁ := (H M).si.trans h
  have h₂ := (H M).rs.trans h₁
  rw [n.eps]
  exact div_pos (mul_pos (n.Bpos h) (n.Bpos ((H M).ar.trans h₂)))
    (mul_pos (n.Bpos h₁) (n.Bpos h₂))

theorem upperH :
    n.oddFee true * (frame M).eps n.x =
      (frame M).S.p * ((frame M).ρ - n.x) * ((frame M).π - n.x) := by
  have hp : (frame M).S.p = (H M).γ * (H M).δ / (k M * (H M).n) := by
    change (H M).p = _
    rw [Pair.p,show (H M).κ = 1 from (same_top M).1,
      show (H M).μ = 1 from (same_top M).2,one_mul,one_mul]
  have h := n.hi
  have h₁ := (H M).si.trans h
  have h₂ := (H M).rs.trans h₁
  have hv := n.Bpos h
  have hw := n.Bpos h₁
  have hr := n.Bpos h₂
  have ha := n.Bpos ((H M).ar.trans h₂)
  rw [n.eps,oddFee,n.edge,hp]
  change (H M).μ * (n.B (H M).ρ*n.B (H M).π*n.B (H M).γ*n.B (H M).δ) / _ * _ = _
  rw [show (H M).μ = 1 from (same_top M).2,n.shift' _ (H M).gp,n.shift' _ (H M).dp,ho]
  change 1 * (_ * (_ * ((frame M).π - n.x)) * (_ * ((frame M).ρ - n.x))) / _ * _ = _
  field_simp [(H M).kp.ne',(H M).np.ne']

end Node
end
end SPR.N9.Pencil

