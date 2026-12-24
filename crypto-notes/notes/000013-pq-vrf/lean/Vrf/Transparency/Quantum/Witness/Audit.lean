import Vrf.Transparency.Quantum.Proof.Lucky
import Vrf.Transparency.Witness.PinsSound
/-! # Witnesses, controls and pins for the audit without extraction -/
noncomputable section
namespace Vrf.Transparency.Post.Small
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Toy Merkle Agreement Agreement.Small
section
variable {G S W P α : Type} {RG : G → Type} {rel : S → W → Prop}
theorem sent_sound (E : Env (G ⊕ Empty) (Two RG fun _ => Unit)) (B) : (sent rel).sound E B = 0 :=
  pr_zero E (Hop.leaves_bind (Hop.leaves_true B) fun x _ u => u.2 ⟨x.2, of_decide_eq_true u.1⟩)
/-- Witness: proofs that send the witness are sound with no error, on oracles that are tables. -/
theorem premises (rel : S → W → Prop) : Sound (sent rel) (.random nofun) (fun _ _ _ => 0) ∧ (∀ s π, NoDraw ((sent rel).verify s π)) ∧
    Whole (Env.random (R := fun _ : Empty => Unit) nofun) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => (sent_sound _ _).le, fun _ _ => trivial, (Core.tables.1 _ _).1 _⟩
/-- A verifier that accepts everything. -/
def lax (rel : S → W → Prop) : System rel (fun _ : Empty => Unit) W Unit := { sent rel with verify := fun _ _ => pure true }
end
/-- Pin: the liar takes the first statement with no witness, and the default only if all have one. -/
theorem liar_pin : let rel (s w : ℕ) := s = 2 * w
    liar (G := Empty) (RG := fun _ => Unit) (V := fun _ : Empty => Unit) rel (9, 0) id (pure [(2, 1), (3, 2), (5, 3)]) = pure (3, 2) ∧
    liar (G := Empty) (RG := fun _ => Unit) (V := fun _ : Empty => Unit) rel (9, 0) id (pure [(2, 1), (4, 2)]) = pure (9, 0) := by
  have a : ∃ w, 2 = 2 * w := ⟨1, rfl⟩
  have b : ∃ w, 4 = 2 * w := ⟨2, rfl⟩
  have c : ¬ ∃ w, 3 = 2 * w := by omega
  constructor <;> simp only [liar, map_pure, id, List.find?, a, b, c, not_true, not_false_eq_true, decide_true, decide_false, Option.getD]
/-- Pin: a list wins the game on binding exactly if two keys open one of its members. -/
theorem doubles_pin {Q Pub Key : Type} {A : Q → Type} (opens : Pub → Key → Prop) (E : Env Q A) (l : List Pub) :
    doubles opens E (pure l) = if ∃ p ∈ l, ∃ k k', k ≠ k' ∧ opens p k ∧ opens p k' then 1 else 0 := by
  rw [doubles, map_pure, Math.pr_pure]; congr!
/-- Pin: with no query and a hash of one bit, one point named twice wins only by the empty value, and two points also by a collision. -/
theorem breaks_pin (E : Env Empty fun _ => Unit) : breaks (A := Bool) E false (pure (true, true)) = 1 / 2 ∧
    breaks (A := Bool) E false (pure (true, false)) = 3 / 4 := by
  have key (x : Bool × Bool) : breaks (A := Bool) E false (pure x) = (Env.random fun _ => unif Bool).Pr (do
      let u : Bool ← call x.1; let v : Bool ← call x.2; pure (x.1 ≠ x.2 ∧ u = v ∨ u = false)) :=
    by rw [Env.Pr, ← ((Core.sides _ _ _ _ (fun _ => Unit) _).1 E).1]; rfl
  constructor <;> rw [key] <;> simp [Env.Pr, Env.law_random, lazy, call, bind_eq, Prog.bind, pure, tsum_fintype]
  rw [ENNReal.inv_two_add_inv_two, ENNReal.toReal_add (by finiteness) (by finiteness)]; norm_num

abbrev Tw := Twice F8 F8 (Alternating.Pub Unit F8) (Bool × F8) Bool (Free (Bool × F8) F8 Bool) (F8 × F8)
/-- A tree with one leaf at `y`, shown at `y` and at `y'` for the input 1. -/
def twoLabels (p : Bool × F8) (y y' k k' : F8) : Tw :=
  ⟨[(.direct (pub p) [(1, y)], k, k), (.direct (pub p) [(1, y')], k', k')], T.root p [(y, true)], 1,
    (p, T.path y T.bits [(y, true)]), (p, T.path y' T.bits [(y, true)])⟩
theorem twoLabels_wins (p) {y y' : F8} (k k') (n : y ≠ y') : let o := twoLabels p y y' k k'
    Looks pub T (o.proofs.map (·.1)) o.root o.u o.a ∧ Looks pub T (o.proofs.map (·.1)) o.root o.u o.a' ∧ o.a.2.leaf ≠ o.a'.2.leaf :=
  have h := Merkle.complete _ _ _ _ T p [(y, true)] y free_apart (by simp)
  have h' := Merkle.complete _ _ _ _ T p [(y, true)] y' free_apart (by simp)
  ⟨⟨⟨_, .head _, List.mem_singleton.2 (congrArg _ h.2.1)⟩, h.1⟩, ⟨⟨_, .tail _ (.head _), List.mem_singleton.2 (congrArg _ h'.2.1)⟩, h'.1⟩,
    fun e => by simpa [find, n] using h.2.2.symm.trans (e.trans h'.2.2)⟩
theorem no_break {α : Type} (E : Env (Empty ⊕ Empty) (Two (fun _ => Unit) fun _ => Unit)) (s : α → List _) (B) :
    E.Pr ((·.isSome) <$> collider s T.Holds B) = 0 := by
  rw [pr_collider]; exact pr_zero E (Hop.leaves_map _ fun _ ⟨b, _, h⟩ => free_safe _ b h)
theorem no_double (E : Env (Empty ⊕ Empty) (Two (fun _ => Unit) fun _ => Unit)) (B) : doubles L.opens E B = 0 :=
  pr_zero E (Hop.leaves_map _ fun _ ⟨_, _, _, _, n, a, b⟩ => n (F8.E_key _ _ _ (a.trans b.symm)))
/-- Control: with a verifier that accepts everything the game is won, the liar wins, and the other terms are zero. -/
theorem false_statement (E d₀) : let B : World (fun _ : Empty => Unit) (fun _ : Empty => Unit) Tw := pure (twoLabels (false, 1) 3 4 1 1)
    Twice.forks L pub T (lax _) E B = 1 ∧ (lax L.rel).sound E (liar L.rel d₀ (·.proofs) B) = 1 ∧
    doubles L.opens E (Twice.namer pub B) = 0 ∧ E.Pr ((·.isSome) <$> Twice.collider T B) = 0 := by
  intro B
  have w : Twice.forks L pub T (lax _) E B = 1 := pr_one E ⟨by simp, twoLabels_wins _ 1 1 (by decide)⟩
  refine ⟨w, ?_, no_double _ _, no_break _ _ _⟩
  have a : ∃ w, L.rel (.direct (pub (false, 1)) [(1, 3)]) w := ⟨_, proofs none [] _ (.head _)⟩
  have b : ¬ ∃ w, L.rel (.direct (pub (false, 1)) [(1, 4)]) w := by
    simp only [Labelling.rel, Alternating.labelling, label, pub, List.forall_mem_singleton]; decide +kernel
  simp only [B, liar, twoLabels, map_pure, List.find?, a, b, not_true, not_false_eq_true, decide_true, decide_false, Option.getD]
  exact pr_one E ⟨rfl, b⟩
/-- Keys 0 and 1 agree at the point 0 and nowhere else. -/
def twin (k : F8) : Equiv.Perm F8 := if k = 1 then .refl _ else F8.E k
abbrev L' := Alternating.labelling (S := Unit) twin
/-- Control: with two keys for one public key the game is won by true statements, and the namer wins. -/
theorem two_keys (E d₀) : let B : World (fun _ : Empty => Unit) (fun _ : Empty => Unit) Tw := pure (twoLabels (false, 0) 2 1 0 1)
    Twice.forks L' pub T (sent _) E B = 1 ∧ (sent L'.rel).sound E (liar L'.rel d₀ (·.proofs) B) = 0 ∧
    doubles L'.opens E (Twice.namer pub B) = 1 ∧ E.Pr ((·.isSome) <$> Twice.collider T B) = 0 := by
  refine ⟨wins_one E ⟨?_, twoLabels_wins _ 0 1 (by decide)⟩, sent_sound _ _, pr_one E ⟨_, .head _, 0, 1, by decide, ?_⟩, no_break _ _ _⟩
  · simp only [twoLabels, List.forall_mem_cons, Labelling.rel, Alternating.labelling, label, pub]
    exact ⟨by decide +kernel, by decide +kernel, nofun⟩
  · simp only [twoLabels, Alternating.labelling, pub]; decide +kernel
/-- Control: with a constant hash the audited game is won, and only the collider wins with it. -/
theorem constant_hash (E d₀) : let B : World (fun _ : Empty => Unit) (fun _ : Empty => Unit) _ := pure (swing (some true) none)
    Run.forks L pub flat (sent _) E B = 1 ∧ (sent L.rel).sound E (liar L.rel d₀ (·.proofs) B) = 0 ∧
    doubles L.opens E (Run.namer pub B) = 0 ∧ E.Pr ((·.isSome) <$> Run.collider flat B) = 1 := by
  refine ⟨run_won E nofun, sent_sound _ _, no_double _ _, ?_⟩
  rw [Run.collider, pr_collider]
  exact pr_one E ⟨.zero _, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, .head _, List.mem_append_right _
    (List.mem_map_of_mem (.head _))⟩), rfl⟩
/-- Pin: the namers print the public key of the lookups, or those of the audited epochs, and nothing else. -/
theorem namer_pin : Twice.namer (R := fun _ : Empty => Unit) (V := fun _ : Empty => Unit) pub (pure (twoLabels (false, 0) 2 1 0 1)) =
      pure [pub (false, 0)] ∧
    Run.namer (R := fun _ : Empty => Unit) (V := fun _ : Empty => Unit) pub (pure (Agreement.Small.run none [])) = pure [pub (false, 1), pub (true, 3)] :=
  ⟨rfl, rfl⟩
/-- Witness: on the honest rotation all premises hold and all terms are zero. -/
theorem honest_run (E d₀) :
    let B : World (fun _ : Empty => Unit) (fun _ : Empty => Unit) Rn := pure (Agreement.Small.run (some [(3, 1)]) [(1, true)])
    T.Apart ∧ (∀ k p, (L.label k p).Injective) ∧ Counted Qrom.all Sum.isRight 1 0 0 0 B ∧
    wins (sent L.rel) E B (·.proofs) (fun o => o.Passes pub T (o.proofs.map (·.1))) = 1 ∧ (sent L.rel).sound E (liar L.rel d₀ (·.proofs) B) = 0 ∧
    doubles L.opens E (Run.namer pub B) = 0 ∧ E.Pr ((·.isSome) <$> Run.collider T B) = 0 :=
  ⟨free_apart, one_to_one.1 _ _ _ _, (Counted.classical (p := pure _) (h := 0) trivial).mono zero_le_one le_rfl le_rfl le_rfl,
    wins_one E ⟨honest.1, honest.2.1⟩, sent_sound _ _, no_double _ _, no_break _ _ _⟩
end Vrf.Transparency.Post.Small
