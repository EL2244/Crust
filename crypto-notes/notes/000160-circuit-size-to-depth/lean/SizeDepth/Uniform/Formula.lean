import SizeDepth.Uniform.Rules
import SizeDepth.Formula

/-! The formula is uniform if the program is. It is described by a few equations, the steps of the program and the constants
of the field. -/

noncomputable section

namespace SizeDepth

open Complexity Expr

variable {Ω ι : Type} [Coded ι] {e : Ω → Tree} {S : Ω → Shape} {step : Ω → Program ι}

/-- The exponents in the trace are found by repeated squaring. -/
theorem btime_doubling {c : Ω → ℕ} (hu : BTime e fun ω => (S ω).u) (hc : BTime e c) : BTime e fun ω => doubling (S ω).u (c ω) :=
  (BTime.const 2).powMod hc ((BTime.const 3).mulNat hu) fun _ => NeZero.pos _

theorem ptime_rootBit {u p η : Ω → ℕ} (hu : BTime e u) (hp : BTime e p) (hη : BTime e η) :
    PTime e fun ω => rootBit (u ω) (p ω) (η ω) := by polytime

theorem uniform_blockPoly {t b j : Ω → ℕ} (hstep : Uniform (ext e fun _ => Binary ℕ) fun p => step p.1 p.2.val)
    (ht : BTime e t) (hb : BTime e b) (hj : BTime e j) : Uniform e fun ω => (step ω).blockPoly (t ω) (b ω) (j ω) := by
  have : Uniform (ext e fun _ => Binary ℕ) fun p => step p.1 (t p.1 + p.2.val) :=
    hstep.pull (fun p : Σ _, Binary ℕ => ⟨p.1, ⟨t p.1 + p.2.val⟩⟩) (ptree_ext.node (ht.weaken.addNat (.val .var)))
  polytime

variable (hH : BTime e fun ω => (S ω).H) (hK : BTime e fun ω => (S ω).K) (hW : BTime e fun ω => (S ω).W)
  (hu : BTime e fun ω => (S ω).u) (hℓ : BTime e fun ω => (S ω).ℓ)
  (hstep : Uniform (ext e fun _ => Binary ℕ) fun p => step p.1 p.2.val)

include hW hu in
theorem uniform_readBit {n : Ω → ℕ} (hn : BTime e n) : Uniform e fun ω => (S ω).readBit (ι := ι) (n ω) := by
  polytime [btime_doubling, ptime_rootBit]

include hK hW hu hstep in
theorem uniform_equation {v j p : Ω → ℕ} (hv : BTime e v) (hj : BTime e j) (hp : BTime e p) :
    Uniform e fun ω => (S ω).equation (step ω) (v ω) (j ω) (p ω) := by
  polytime [uniform_blockPoly, uniform_readBit, ptime_rootBit]

include hK hW hu hstep in
/-- The unknowns of the first `N` blocks have short names, so their equations define uniform formulas. -/
theorem uniform_solve {N : Ω → ℕ} (hN : BTime e N) :
    Uniform (ext e fun _ => Leaf ι ⊕ Unknown) fun p => (S p.1).solve (step p.1) (N p.1) p.2 := by
  let InRange (ω) (a : Unknown) : Prop := a.1.val < N ω ∧ a.2.1.val < (S ω).W ∧ a.2.2.val < 2 * (S ω).u
  let formula (ω) (a : {a // InRange ω a}) : Expr Guess (Leaf ι) :=
    ((S ω).equation (step ω) a.1.1.val a.1.2.1.val a.1.2.2.val).subst ((S ω).solve (step ω) (a.1.1.val - ((S ω).K - 1)))
  let call (ω) (v : ℕ) (i : Leaf ι ⊕ Unknown) : Expr Guess (Leaf ι ⊕ {a // InRange ω a}) :=
    i.elim (fun leaf => var (.inl leaf)) fun a => if h : InRange ω a then if a.1.val < v then var (.inr ⟨a, h⟩) else 0 else 0
  have solved (ω) {v} (le : v ≤ N ω) (i) : (S ω).solve (step ω) v i = (call ω v i).subst (Sum.elim var (formula ω)) := by
    rcases i with _ | ⟨⟨v'⟩, ⟨j⟩, ⟨q⟩⟩ <;> rw [Shape.solve]
    · rfl
    · simp only [call, Sum.elim_inr]
      have : InRange ω (⟨v'⟩, ⟨j⟩, ⟨q⟩) ↔ v' < N ω ∧ j < (S ω).W ∧ q < 2 * (S ω).u := .rfl
      split_ifs with _ inRange _ inRange <;> first | rfl | (rw [this] at inRange; omega)
  have short : Bounded e fun ω => {a // InRange ω a} :=
    let ⟨b, hb, le⟩ := (SmallIf.le_binary hN).prod ((SmallIf.le_binary hW).prod (.le_binary ((BTime.const 2).mulNat hu)))
    ⟨b, hb, fun ω a => le ω a.1 ⟨a.2.1.le, a.2.2.1.le, a.2.2.2.le⟩⟩
  have uniform := Uniform.of_equations (F := formula)
    (fun ω a => ((S ω).equation (step ω) a.1.1.val a.1.2.1.val a.1.2.2.val).subst fun i => call ω (a.1.1.val - ((S ω).K - 1)) i)
    (fun ω a => by simp only [subst_subst, ← solved ω ((Nat.sub_le ..).trans a.2.1.le)]; rfl)
    (fun ω a _ => by
      rw [Shape.equation]
      split
      · exact nofun
      · rw [subst_sumRange]; exact sumRange_ne_var fun _ => nofun)
    short (by dsimp only [call, InRange]; polytime [uniform_equation])
  refine .congr (.subst (F := fun p => call p.1 (N p.1) p.2) (f := fun p i => i.elim (fun i => var i) (formula p.1))
    (by dsimp only [call, InRange]; polytime) ?_) fun p => solved p.1 le_rfl p.2
  exact .sumElim .var (.var .var) (uniform.pull _ (PTree.ext_map (e := e)
    (e' := ext (ext e fun _ => Leaf ι ⊕ Unknown) fun p => Leaf ι ⊕ {a // InRange p.1 a})
    (φ := fun p => p.1.1) PTree.self.fst.fst _))

include hH hK hu hℓ in
theorem uniform_coordinate {F : Ω → Expr Guess (Leaf ι)} (hF : Uniform e F) (J : Fin 3) :
    Uniform e fun ω => (S ω).coordinate J (F ω) := by
  have next (k : Fin 3) : PTime (ext e fun _ => Fin 3) fun p => p.2 + k := .of_finite (· + k)
  have := next 1; have := next 2
  refine hF.rewrite (fun ω => (S ω).coordinate) (fun ω J label => label.elim
    (fun leaf => leaf.elim (fun i => var (.inl i) * (S ω).indexIs J 0 0) fun a => 1 * (S ω).indexIs J a.1.val a.2.val)
    fun o =>
      if o.parts.1 ≤ 2 then (o.rename .inl).node 0 0 * (S ω).indexIs J 0 0 -- a leaf
      else if o.parts.1 = 4 then -- a multiplication
        (S ω).sumIndex (J + 1) <| (S ω).sumIndex (J + 2) <|
          (S ω).structureConstant (J + 1) (J + 2) J * (var (.inr (J + 1, false)) * var (.inr (J + 2, true)))
      else (o.rename .inl).node (var (.inr (J, false))) (var (.inr (J, true))))
    (fun ω J a => ?_) ?_ (by clear next; polytime [ptime_rootBit, ptime_testBit]) J
  · rcases a with (_ | _) | (_ | ⟨_, _⟩) | _ | _ | _ | _ <;> rw [Shape.coordinate] <;>
      simp only [Expr.label, Expr.child, Sum.elim_inl, Sum.elim_inr, Op.parts, Op.rename, Op.node] <;>
      simp [Shape.indexIs, Shape.sumIndex, Shape.structureConstant, Shape.entryIs]
  · rintro ω J ((_ | _) | (_ | _) | _ | _ | _ | _) call <;> simp [Op.parts, Op.rename, Op.node] <;> exact nofun

include hH hK hW hu hℓ hstep in
/-- **The formula is uniform.** -/
theorem uniform_recycled {n : Ω → ℕ} (hn : BTime e n) : Uniform e fun ω => (S ω).recycled (step ω) (n ω) := by
  have tested : Uniform e fun ω => (S ω).tested (ι := ι) (n ω) := by polytime [uniform_readBit]
  have total : Uniform e fun ω => (S ω).total (step ω) (n ω) :=
    .sum (.const _) (by polytime) <| .mul (by polytime) <| .sum (.const _) (by polytime) <|
      tested.subst (uniform_solve hK hW hu hstep ((hH.mulNat hK).addNat hK))
  exact .sum (.const _) (by polytime) <| .mul (by polytime [ptime_testBit]) <| .mul (by polytime [ptime_testBit]) <|
    uniform_coordinate hH hK hu hℓ total 0

end SizeDepth
