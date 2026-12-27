import SPR.N9.FifthBox.Point

/-!
# The cuts cover the full open region, including their common edges
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

theorem Fits.tighten (r : p.Fits b) : p.Fits b.order :=
  ⟨r.l,r.L.best ((Hi.one.sub r.o p.ot.le).to p.lp.le (by linarith [p.room])),
    r.o,r.O.best ((Hi.one.sub r.l p.lt.le).to p.op.le (by linarith [p.room])),r.a,r.A⟩

private theorem cover {x : ℝ} (hx : 0 < x) (i : Nat) : Hi i x ∨ Lo i x :=
  (le_total x (val i)).imp (fun h => ⟨hx.le,h⟩) id

theorem Fits.split (r : p.Fits b) : p.Fits b.cut.1 ∨ p.Fits b.cut.2 := by
  unfold Cell.cut
  dsimp only
  split
  · rcases cover p.lp ((b.l+b.L)/2) with h|h
    · exact Or.inl ⟨r.l,h,r.o,r.O,r.a,r.A⟩
    exact Or.inr ⟨h,r.L,r.o,r.O,r.a,r.A⟩
  split
  · rcases cover p.op ((b.o+b.O)/2) with h|h
    · exact Or.inl ⟨r.l,r.L,r.o,h,r.a,r.A⟩
    exact Or.inr ⟨r.l,r.L,h,r.O,r.a,r.A⟩
  rcases cover p.ap ((b.a+b.A)/2) with h|h
  · exact Or.inl ⟨r.l,r.L,r.o,r.O,r.a,h⟩
  exact Or.inr ⟨r.l,r.L,r.o,r.O,h,r.A⟩

theorem Fits.room (r : p.Fits b) : Hi b.s p.s :=
  Hi.one.sub (r.l.add r.o) p.room.le

theorem vscale (k i : Nat) : val (k*i) = k * val i := by
  rw [val,val,Nat.cast_mul,mul_div_assoc]

theorem hi_scale {i : Nat} {x : ℝ} (k : Nat) (h : Hi i x) : Hi (k*i) (k*x) :=
  ⟨mul_nonneg (Nat.cast_nonneg _) h.nn,(mul_le_mul_of_nonneg_left h.le
    (Nat.cast_nonneg _)).trans_eq (vscale k i).symm⟩

theorem lo_scale {i : Nat} {x : ℝ} (k : Nat) (h : Lo i x) : Lo (k*i) (k*x) := by
  rw [Lo,vscale]
  exact mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)

theorem Fits.c_lower (r : p.Fits b) :
    Lo (unit + quot (4 * (unit-b.O)) (5 * b.A)) p.C := by
  have h := (lo_scale 4 (Lo.one.sub r.O p.ot.le)).div
    (hi_scale 5 r.A) (mul_pos (by norm_num) p.ap)
  norm_num at h
  exact Lo.one.add h

theorem Fits.lever (r : p.Fits b) : Hi b.G (p.l/p.C) :=
  r.L.div r.c_lower (Nat.add_pos_left (by decide : 0 < unit) _)

end Point

end
end SPR.N9.FifthBox
