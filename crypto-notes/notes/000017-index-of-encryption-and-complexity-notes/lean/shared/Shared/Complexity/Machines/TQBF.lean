import Shared.Complexity.Machines.Games
import Shared.Complexity.Classes.Recognized
import Shared.Complexity.PolyTime.Machine.Gates

/-! The theorem of Stockmeyer and Meyer: TQBF is complete for PSPACE. -/

noncomputable section

namespace Complexity

open ProofSystems

/-- The clauses that forbid the triples of values which the constraints do not allow. -/
private def clausesOf {J : Type} [Coded J] [Finite J] (scope : J → ℕ × ℕ × ℕ) (allows : J → F2 × F2 × F2 → Bool) : CNF ℕ :=
  ((allOf (J × F2 × F2 × F2)).filter fun p => decide (allows p.1 p.2 = false)).map fun p =>
    [((scope p.1).1, decide (p.2.1 = 0)), ((scope p.1).2.1, decide (p.2.2.1 = 0)), ((scope p.1).2.2, decide (p.2.2.2 = 0))]

private theorem holds_clausesOf {J : Type} [Coded J] [Finite J] (scope : J → ℕ × ℕ × ℕ) (allows : J → F2 × F2 × F2 → Bool)
    (y : ℕ → F2) : ((clausesOf scope allows).Holds fun i => decide (y i = 1)) ↔
      ∀ j, allows j (y (scope j).1, y (scope j).2.1, y (scope j).2.2) = true := by
  have literal : ∀ a b : F2, decide (a = 1) = decide (b = 0) ↔ a ≠ b := by decide
  simp only [CNF.Holds, clausesOf, List.forall_mem_map, List.forall_mem_filter, mem_allOf, true_imp_iff, decide_eq_true_iff,
    Clause.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, literal]
  refine ⟨fun h j => ?_, fun h ⟨j, a, b, c⟩ no => ?_⟩
  · by_contra no
    simpa using h (j, _, _, _) (Bool.eq_false_iff.2 no)
  · by_contra same
    simp only [not_or, ne_eq, not_not] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    exact nomatch (h j).symm.trans no

section
variable {n s : ℕ}

/-- The variable of a wire: first the inputs, then the two constants, then the gates. -/
private def wireVar (v : Fin n ⊕ F2 ⊕ Fin s) : ℕ := Sum.elim (fun i => i.val) (Sum.elim (fun c => n + c.val) fun g => n + 2 + g.val) v

private def seen (g : Fin s) (v : Fin n ⊕ F2 ⊕ Fin s) : ℕ := if wireVar v < n + 2 + g.val then wireVar v else n

private def gateClauses (C : Gates (Fin n) Unit s) : CNF ℕ :=
  clausesOf (J := Option (Fin s))
    (fun j => j.elim (n, n + 1, wireVar (C.out ())) fun g => (seen g (C.left g), seen g (C.right g), n + 2 + g.val))
    fun j b => j.elim (decide (b = (0, 1, 1))) fun g => decide (b.2.2 = C.op g b.1 b.2.1)

private theorem holds_gateClauses (C : Gates (Fin n) Unit s) (y : ℕ → F2) :
    ((gateClauses C).Holds fun i => decide (y i = 1)) ↔
      (y n = 0 ∧ y (n + 1) = 1) ∧ (C.value (fun i => y i) = fun g : Fin s => y (n + 2 + g)) ∧ C.run (fun i => y i) () = 1 := by
  rw [gateClauses, holds_clausesOf, Option.forall]
  simp only [Option.elim_none, Option.elim_some, decide_eq_true_iff, Prod.mk.injEq, ← and_assoc (a := y n = 0)]
  rw [and_assoc]
  refine and_congr_right fun ⟨zero, one⟩ => ?_
  have const (c : F2) : y (n + c.val) = c := by rcases F2.eq_zero_or_one c with rfl | rfl; exacts [zero, one]
  have sees (g v) : y (seen g v) = Gates.read (fun i : Fin n => y i) (fun g : Fin s => y (n + 2 + g)) g v := by
    rcases v with i | c | g'
    · exact congrArg y (ite_eq_left (show i.val < _ by omega))
    · exact (congrArg y (ite_eq_left (show n + c.val < _ by have := ZMod.val_lt c; omega))).trans (const c)
    · by_cases h : g' < g <;> simp [seen, wireVar, Gates.read, h, zero]
  have out (h : C.value (fun i => y i) = fun g : Fin s => y (n + 2 + g)) : C.run (fun i => y i) () = y (wireVar (C.out ())) := by
    rw [Gates.run_apply, h]
    rcases C.out () with i | c | g
    exacts [rfl, (const c).symm, rfl]
  simp only [sees]
  exact ⟨fun ⟨h, gates⟩ =>
      have eq := C.value_unique (w := fun g : Fin s => y (n + 2 + g)) (fun i => y i) fun g => of_decide_eq_true (gates g)
      ⟨eq, (out eq).trans h⟩,
    fun ⟨eq, h⟩ => ⟨(out eq).symm.trans h, fun g =>
      decide_eq_true (by simpa only [eq] using C.value_eq (fun i => y i) g)⟩⟩

private theorem run_iff_gateClauses (C : Gates (Fin n) Unit s) {w : List Bool} (hw : w.length = n) :
    C.run (fun i => if w.getD i false = true then 1 else 0) () = 1 ↔
      ∃ z : List Bool, z.length = 2 + s ∧ (gateClauses C).Holds fun i => (w ++ z).getD i false := by
  have spec (z : List Bool) := holds_gateClauses C fun i => if (w ++ z).getD i false = true then 1 else 0
  have back : ∀ b : Bool, decide ((if b = true then 1 else 0 : F2) = 1) = b := by decide
  have front (z : List Bool) (i : Fin n) : (w ++ z).getD i false = w.getD i false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hw ▸ i.2), List.getD_eq_getElem?_getD]
  simp only [back, front] at spec
  refine ⟨fun h => ?_, fun ⟨z, _, h⟩ => ((spec z).1 h).2.2⟩
  have rear (z : List Bool) (j : ℕ) : (w ++ z).getD (n + j) false = z.getD j false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hw, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
  refine ⟨false :: true :: List.ofFn fun g => decide (C.value (fun i => if w.getD i false = true then 1 else 0) g = 1),
    by simp only [List.length_cons, List.length_ofFn]; omega, (spec _).2 ⟨⟨ite_eq_right ?_, ite_eq_left (rear _ 1)⟩, funext fun g => ?_, h⟩⟩
  · exact Bool.eq_false_iff.1 (rear _ 0)
  · rw [Nat.add_assoc, rear, Nat.add_comm 2]
    simpa using F2.eq_ite _

end

/-- A predicate that is decided in polynomial time is a CNF with extra variables. -/
theorem PDec.exists_cnf_with_inputs {α : Type} {e : α → Tree} {r : α → List Bool → Prop} {n : α → ℕ}
    (hr : PDec (ext e fun _ => List Bool) fun x => r x.1 x.2) (hn : PTime e n) :
    ∃ (Φ : α → CNF ℕ) (k : α → ℕ), PTime e Φ ∧ PTime e k ∧ ∀ a w, w.length = n a →
      (r a w ↔ ∃ z : List Bool, z.length = k a ∧ (Φ a).Holds fun i => (w ++ z).getD i false) := by
  classical
  have bits : PTime (ext e fun a => Fin (n a) → F2) fun p => List.ofFn fun i => decide (p.2 i = 1) := by ptime
  obtain ⟨s, C, ⟨hs, hop, hl, hr', hout⟩, run⟩ := PTime.exists_uGates (e := e) (ι := fun a => Fin (n a)) (κ := fun _ => Unit)
    (f := fun a x _ => if r a (List.ofFn fun i => decide (x i = 1)) then 1 else 0)
    (.pi_const fun _ => .ite (hr.substAlong (p := r) Sigma.fst ptree_ext bits) (.const 1) (.const 0)) (.fin hn) (.const Unit)
  refine ⟨fun a => gateClauses (C a), fun a => 2 + s a, ?_, (PTime.const 2).addNat hs, fun a w hw => ?_⟩
  · dsimp only [gateClauses, clausesOf, seen, wireVar]
    ptime
  · have eq : (List.ofFn fun i : Fin (n a) => decide ((if w.getD i false = true then 1 else 0 : F2) = 1)) = w :=
      List.ext_getElem (by simp [hw]) fun i _ hi => by cases h : w[i] <;> simp [hi, h]
    rw [← run_iff_gateClauses _ hw, run]
    simp only [eq]
    by_cases h : r a w <;> simp [h]

theorem hardFor_PSPACE_TQBF : HardFor PSPACE TQBF := fun _ h => by
  obtain ⟨q, r, hq, hr, game⟩ := exists_game_of_mem_PSPACE h
  obtain ⟨Φ, k, hΦ, hk, spec⟩ := hr.exists_cnf_with_inputs hq.length
  exact ⟨fun x => (q x ++ List.replicate (k x) false, Φ x), ((hq.append (hk.replicate (.const false))).pair hΦ).polyTime,
    fun x => (game x).trans <| .trans (quantified_congr fun w hw => (spec x w hw).trans (quantified_replicate_false _).symm)
      (quantified_append (p := fun w => (Φ x).Holds fun i => w.getD i false) (q x) (List.replicate (k x) false)).symm⟩

theorem spaceDec_TQBF : SpaceDec enc (· ∈ TQBF) :=
  SpaceDec.quantified (r := fun (F : List Bool × CNF ℕ) x => ∀ C ∈ F.2, ∃ l ∈ C, x.getD l.1 false = l.2)
    (PDec.space (by ptime)) PTime.self.fst

/-- **TQBF is complete for PSPACE.** -/
theorem completeFor_PSPACE_TQBF : CompleteFor PSPACE TQBF := by
  refine ⟨mem_PSPACE_iff.2 ?_, hardFor_PSPACE_TQBF⟩
  have read : PTime enc fun x => (ofPrefix (List Bool × List (List (ℕ × Bool))) x).getD ([], []) := by ptime
  refine ((spaceDec_TQBF.pull _ read).and (PDec.eq read.encode .self).space).congr fun x => ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨F, h, rfl⟩
  rw [ofPrefix_encode]
  exact ⟨h, rfl⟩

end Complexity
