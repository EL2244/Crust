import BraidConjugacy.Circle.Chords

/-!
# Checking a picture

The tactic `by_picture [h₁, …, hₖ]` proves a statement about the order of a few points from the given hypotheses by
trying every way in which the points can lie. It places them one at a time, in the order in which they first appear,
and stops as soon as the claim is settled. The search runs in the kernel.
-/

noncomputable section

namespace BraidConjugacy

/-- A statement about the order of numbered points. -/
inductive Picture
  | lt (i j : ℕ) | le (i j : ℕ) | eq (i j : ℕ) | cyc (i j k : ℕ) | false
  | and (p q : Picture) | or (p q : Picture) | imp (p q : Picture) | iff (p q : Picture)

namespace Picture

variable {α : Type*} [LinearOrder α]

/-- The statement is true of the points `v 0, v 1, …`. -/
def Holds (v : ℕ → α) : Picture → Prop
  | lt i j => v i < v j
  | le i j => v i ≤ v j
  | eq i j => v i = v j
  | cyc i j k => Cyc (v i) (v j) (v k)
  | false => False
  | and p q => p.Holds v ∧ q.Holds v
  | or p q => p.Holds v ∨ q.Holds v
  | imp p q => p.Holds v → q.Holds v
  | iff p q => p.Holds v ↔ q.Holds v

/-- If `b` then `x` else `y`. Here and below we use recursors directly, since the kernel evaluates them fastest. -/
def pick (b x y : Bool) : Bool := b.rec y x

/-- The ranks `r` of the first `m` points force the statement to have the given truth value. -/
def forced (m : ℕ) (r : ℕ → ℕ) (p : Picture) : Bool → Bool :=
  p.rec
    (lt := fun i j b => pick (m.ble i) .false <| pick (m.ble j) .false <| pick ((r j).ble (r i)) (!b) b)
    (le := fun i j b => pick (m.ble i) .false <| pick (m.ble j) .false <| pick ((r i).ble (r j)) b !b)
    (eq := fun i j b => pick (m.ble i) .false <| pick (m.ble j) .false <| pick ((r i).beq (r j)) b !b)
    (cyc := fun i j k b => pick (m.ble i) .false <| pick (m.ble j) .false <| pick (m.ble k) .false <|
      pick (pick ((r j).ble (r i)) (pick ((r k).ble (r j)) true ((r i).ble (r k)))
        (pick ((r k).ble (r j)) ((r i).ble (r k)) .false)) (!b) b)
    (false := fun b => !b)
    (and := fun _ _ p q b => pick b (pick (p b) (q b) .false) (pick (p b) true (q b)))
    (or := fun _ _ p q b => pick b (pick (p b) true (q b)) (pick (p b) (q b) .false))
    (imp := fun _ _ p q b => pick b (pick (p .false) true (q b)) (pick (p true) (q b) .false))
    (iff := fun _ _ p q b => pick (p true) (q b) (pick (p .false) (q !b) .false))

/-- Spread out the ranks, and give the new point `m` the rank `t`. -/
def place (m : ℕ) (r : ℕ → ℕ) (t i : ℕ) : ℕ := (m.ble i).rec (Nat.mul 2 (r i)).succ t

/-- The new point lies before all the others, or on one of them, or just after one. -/
def places (m : ℕ) (r : ℕ → ℕ) : List ℕ :=
  0 :: ((List.range m).map r).eraseDups.flatMap fun s => [2 * s + 1, 2 * s + 2]

/-- The statement is forced however the next `k` points are placed. -/
def check (p : Picture) : (k m : ℕ) → (ℕ → ℕ) → Bool
  | 0, m, r => p.forced m r true
  | k + 1, m, r => p.forced m r true || (places m r).all fun t => p.check k (m + 1) (place m r t)

/-- The ranks are ordered as the first `m` points are. -/
def Ranks (v : ℕ → α) (m : ℕ) (r : ℕ → ℕ) : Prop := ∀ i < m, ∀ j < m, v i < v j ↔ r i < r j

variable {v : ℕ → α} {m : ℕ} {r : ℕ → ℕ}

theorem pick_iff {b x y : Bool} : pick b x y = true ↔ b = true ∧ x = true ∨ ¬ b = true ∧ y = true := by
  cases b <;> simp [pick]

theorem place_eq (t i : ℕ) : place m r t i = if m ≤ i then t else 2 * r i + 1 := by
  simp only [place, ← Nat.ble_eq]
  cases m.ble i <;> rfl

theorem Ranks.of_forced (h : Ranks v m r) (p : Picture) :
    (p.forced m r true → p.Holds v) ∧ (p.forced m r .false → ¬ p.Holds v) := by
  have le (x y : α) : x ≤ y ↔ ¬ y < x := not_lt.symm
  have eq (x y : α) : x = y ↔ ¬ y < x ∧ ¬ x < y := by rw [le_antisymm_iff, le, le]
  induction p with
  | lt i j | le i j | eq i j =>
    refine ⟨fun ok => ?_, fun ok => ?_⟩ <;> simp [forced, pick_iff] at ok <;>
      simp only [Holds, le, eq, h i ok.1 j ok.2.1, h j ok.2.1 i ok.1] <;> omega
  | cyc i j k =>
    refine ⟨fun ok => ?_, fun ok => ?_⟩ <;> simp [forced, pick_iff] at ok <;>
      simp only [Holds, cyc_def, h i ok.1 j ok.2.1, h j ok.2.1 k ok.2.2.1, h k ok.2.2.1 i ok.1] <;> omega
  | false => simp [forced, Holds]
  | and p q hp hq | or p q hp hq | imp p q hp hq | iff p q hp hq =>
    clear le eq h
    simp only [forced, pick_iff, Holds, Bool.not_true, Bool.not_false] at hp hq ⊢
    grind

theorem Ranks.exists_next (h : Ranks v m r) : ∃ t ∈ places m r, Ranks v (m + 1) (place m r t) := by
  suffices ∃ t ∈ places m r, ∀ i < m, (v i < v m ↔ 2 * r i + 1 < t) ∧ (v m < v i ↔ t < 2 * r i + 1) by
    obtain ⟨t, mem, fits⟩ := this
    refine ⟨t, mem, fun i hi j hj => ?_⟩
    rw [place_eq, place_eq]
    split_ifs
    · simp [show i = j by omega]
    · exact (show m = i by omega) ▸ (fits j (by omega)).2
    · exact (show m = j by omega) ▸ (fits i (by omega)).1
    · exact (h i (by omega) j (by omega)).trans (by omega)
  by_cases least : ∀ i < m, v m < v i
  · exact ⟨0, List.mem_cons_self, fun i hi =>
      ⟨iff_of_false (lt_asymm (least i hi)) (by omega), iff_of_true (least i hi) (by omega)⟩⟩
  -- Otherwise the new point lies on or just after the last point that does not exceed it.
  obtain ⟨j, mem, last⟩ := Finset.exists_max_image ((Finset.range m).filter (v · ≤ v m)) v
    (by simpa [Finset.Nonempty] using least)
  simp only [Finset.mem_filter, Finset.mem_range] at mem last
  have listed {t : ℕ} (k : t ∈ [2 * r j + 1, 2 * r j + 2]) : t ∈ places m r :=
    List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨_, List.mem_eraseDups.2 (List.mem_map_of_mem (List.mem_range.2 mem.1)), k⟩)
  obtain same | lt := mem.2.eq_or_lt
  · exact ⟨2 * r j + 1, listed (by simp), fun i hi => by rw [← same, h i hi j mem.1, h j mem.1 i hi]; omega⟩
  refine ⟨2 * r j + 2, listed (by simp), fun i hi => ?_⟩
  by_cases after : v j < v i
  · have := (h j mem.1 i hi).1 after
    have gt := lt_of_not_ge fun le => not_lt_of_ge (last i ⟨hi, le⟩) after
    exact ⟨iff_of_false (lt_asymm gt) (by omega), iff_of_true gt (by omega)⟩
  · have := mt (h j mem.1 i hi).2 after
    have lt := (le_of_not_gt after).trans_lt lt
    exact ⟨iff_of_true lt (by omega), iff_of_false (lt_asymm lt) (by omega)⟩

theorem Ranks.of_check (h : Ranks v m r) {p : Picture} {k : ℕ} (ok : p.check k m r = true) : p.Holds v := by
  induction k generalizing m r with
  | zero => exact (h.of_forced p).1 ok
  | succ k ih =>
    obtain ⟨t, mem, next⟩ := h.exists_next
    exact (Bool.or_eq_true_iff.1 ok).elim (h.of_forced p).1 fun all => ih next (List.all_eq_true.1 all t mem)

theorem holds_of_check (v : ℕ → α) (p : Picture) (k : ℕ) (ok : p.check k 0 id = true) : p.Holds v :=
  Ranks.of_check (fun _ h => absurd h (Nat.not_lt_zero _)) ok

open Lean Meta Elab Tactic

/-- Reads a proposition as a picture, and collects its points. -/
partial def read (e : Expr) : StateRefT (Array Expr) MetaM Expr := do
  let point (x : Expr) : StateRefT (Array Expr) MetaM Expr := do
    if let some i ← (← get).findIdxM? fun y => withReducibleAndInstances (isDefEq x y) then return mkRawNatLit i
    modifyGet fun points => (mkRawNatLit points.size, points.push x)
  let compare (c : Name) (x y : Expr) := return mkApp2 (mkConst c) (← point x) (← point y)
  let join (c : Name) (p q : Expr) := return mkApp2 (mkConst c) (← read p) (← read q)
  let e ← whnfCore e
  match_expr e with
  | LT.lt _ _ x y => compare ``Picture.lt x y
  | LE.le _ _ x y => compare ``Picture.le x y
  | Eq _ x y => compare ``Picture.eq x y
  | Cyc _ _ x y z => return mkApp (← compare ``Picture.cyc x y) (← point z)
  | False => return mkConst ``Picture.false
  | And p q => join ``Picture.and p q
  | Or p q => join ``Picture.or p q
  | Iff p q => join ``Picture.iff p q
  | _ =>
    if let some (p, q) := e.arrow? then return ← join ``Picture.imp p q
    let some e ← unfoldDefinition? e | throwError "not a statement about the order of points:{indentExpr e}"
    read e

/-- Proves a statement about the order of a few points from the given hypotheses, by trying all their positions. -/
elab "by_picture" " [" facts:term,* "]" : tactic => withMainContext do
  let proofs ← facts.getElems.mapM (elabTerm · none)
  let claim ← proofs.foldrM (fun h goal => do mkArrow (← inferType h) goal) (← getMainTarget)
  let (picture, points) ← (read (← instantiateMVars claim)).run #[]
  let list ← mkListLit (← inferType points[0]!) points.toList
  let v ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    mkLambdaFVars #[i] (← mkAppM ``List.getD #[list, i, points[0]!])
  let sound ← mkAppM ``holds_of_check #[v, picture, mkRawNatLit points.size]
  let ok ← mkFreshExprSyntheticOpaqueMVar (← inferType sound).bindingDomain!
  (← getMainGoal).assign (mkAppN (mkApp sound ok) proofs)
  replaceMainGoal [ok.mvarId!]
  evalTactic (← `(tactic| decide +kernel))

end Picture

end BraidConjugacy
