import Vrf.Transparency.Main.Correct
import Vrf.Transparency.Main.HiddenCounts
import Vrf.Transparency.Witness.Hidden
/-! # Runs that meet the premises of correctness, and runs that need them -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Vrf.Math Toy
theorem logged {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) :
    ∀ l, ∀ r ∈ (fixed g (record p l)).support, ∀ e ∈ r.2, e ∈ l ∨ e.2 = g e.1 := by
  induction p with
  | ret a => intro l r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact fun _ => .inl
  | draw d f ih => intro l r hr; obtain ⟨c, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih c l r hr
  | ask x f ih => exact fun l r hr e i => (ih _ _ r hr e i).elim (fun i => (List.mem_cons.1 i).elim (fun e => .inr (e ▸ rfl)) .inl) .inr
theorem reach_record {Q α : Type} {R : Q → Type} {g : (x : Q) → R x} {p : Prog Q R α} {a} (h : fixed g p = .pure a) :
    ∃ r ∈ (fixed g (record p [])).support, r.1 = a := by
  obtain ⟨r, hr⟩ := (fixed g (record p [])).support_nonempty
  refine ⟨r, hr, (PMF.mem_support_pure_iff ..).1 ?_⟩
  rw [← h, ← record_fst p [], fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
/-- A proof is its statement. -/
def echo {S W Z : Type} (rel : S → W → Prop) (V : Z → Type) : System rel V S W :=
  { mute rel V with prove s _ := pure (some s), verify s _ := pure (∃ w, rel s w), simulate s u := pure (some s, u), extract _ s _ := Witness.solve rel s }

namespace Anchored.Small
open Alternating
/-- The runs of `A` on the small directory. -/
def runs (A : Att (Says Bool F8 F8) Prop) := (fixed (tables H₀ (fun _ => (γ₀, ())) fun _ => ()) ((labelling c.E).real (echo c.rel No)
  (record (sealed c (emits c H₀.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) 2 (fun _ => False) false A)) []))).support
theorem reach {A : Att (Says Bool F8 F8) Prop} {Q : _ → Prop}
    (h : Runs (fixedMid c H₀ (γ₀, ()) ![1, 3] ![false, true] true) ((record A []).serve
    (server c H₀.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) 2 (fun _ => False) false) ⟨0, H₀.pub p₀, [], [], fun _ => [], false⟩) (Q ·.1.2)) :
    ∃ r ∈ runs A, (∀ x ∈ Backlog.proofs r.2, x.2 ≠ none) ∧ r.1.2.1 = H₀.pub p₀ ∧ Q r.1.2.2 := by
  obtain ⟨a, h, q⟩ := h
  obtain ⟨r, hr, e⟩ := reach_record (g := fixedBack c H₀ (γ₀, ()) ![1, 3] ![false, true] true)
    (p := sealed c (emits c H₀.digest (fun _ _ => true) (fun l => [l]) (fun l => [l]) 2 (fun _ => False) false A))
    (a := (a.1.1, H₀.pub p₀, a.1.2)) (by rw [fixed_sealed]; exact Gives.bind (a := H₀.pub p₀) rfl (Gives.bind h rfl))
  refine ⟨r, real_reach _ _ (fun j => (![1, 3] j, H₀.pub (pkOf c H₀ ![1, 3] ![false, true] j))) _ _ (fun q => ?_) (fun _ => rfl)
    (fun _ _ _ _ => by simp [echo, fixedBack]) _ _ _ (emits_runs setting (by simp) (by simp) (by simp) (by simp) _ _ A) (fun _ ⟨_, _, i⟩ => nomatch i)
    (fun _ _ e => by cases e) r hr, fun x i => ?_, by rw [e], by rw [e]; exact q⟩
  · rcases q with ((((_ | _) | _ | _) | _ | _ | _) | _) | j | ⟨_, _, _ | _ | _⟩ | _ | _ <;> try trivial
    refine ⟨rfl, ?_⟩
    simp only [Made, labelling, fixed_left, Alternating.labelling, fixed_seq, fixed_sample, fixed_call, fixed_pure, PMF.pure_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨_, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, rfl⟩
  · obtain ⟨⟨q, y⟩, i, e⟩ := List.mem_filterMap.1 i
    have := (logged _ _ _ r hr _ i).resolve_left nofun
    cases q <;> cases e
    exact fun n => nomatch n.symm.trans this
theorem ask {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {g : (x : Q') → R' x} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {x}
    {f : R x → Prog Q R α} {t r m P} (e : Gives g (h x t) r) (e' : Runs g ((record (f r.1) (⟨x, r.1⟩ :: m)).serve h r.2) P) :
    Runs g ((record (.ask x f) m).serve h t) P := e'.imp fun _ e' => ⟨e.bind e'.1, e'.2⟩
/-- Register a name, update it at the epoch `e`, audit, rotate, and look it up. -/
def story (e : ℕ) : Att (Says Bool F8 F8) Prop := do
  let _ ← call (Call.put true 1 1 1 0); let _ ← call (Call.put false 1 1 2 e); let _ ← call (Call.audit [3])
  let _ ← call (Call.rotate 2); let _ ← call (Call.lookup 1); pure True
/-- With the update in a new epoch all premises of `Correct` hold, after a rotation and for a history of two records. With the update
in the epoch of the registration the epochs are out of order, and the lookup is refused. -/
theorem correct_run (e : ℕ) (he : e ≤ 1) : ∃ r ∈ runs (story e), let v := view (fun _ _ => true) false r.1.2.1 r.1.2.2
    (∀ x ∈ Backlog.proofs r.2, x.2 ≠ none) ∧ v.due = [] ∧ v.n = 1 ∧ ∃ l a π, r.1.2.2 = ⟨.lookup 1, some (a, π)⟩ :: l ∧
      (∀ d ∈ v.clock, d.1 ≤ 2) ∧ (v.g 1).at 2 (a.last c H₀ 1 (v.g 1).pk) = none ∧ (a.history c H₀ 1 (v.g 1).pk).length = 2 ∧
      (v.Timely ↔ e = 1) ∧ (e = 0 → ∀ shown, ¬ Accepts c H₀ false shown (v.g 1) 2 1 a) := by
  refine (reach (Q := fun m => let v := view (fun _ _ => true) false (H₀.pub p₀) m
      v.due = [] ∧ v.n = 1 ∧ ∃ l a π, m = ⟨.lookup 1, some (a, π)⟩ :: l ∧
      (∀ d ∈ v.clock, d.1 ≤ 2) ∧ (v.g 1).at 2 (a.last c H₀ 1 (v.g 1).pk) = none ∧ (a.history c H₀ 1 (v.g 1).pk).length = 2 ∧
      (v.Timely ↔ e = 1) ∧ (e = 0 → ∀ shown, ¬ Accepts c H₀ false shown (v.g 1) 2 1 a)) ?_).imp fun r ⟨a, b, d, f⟩ => ⟨a, b, d ▸ f⟩
  refine ask (gives_join 1 rfl (by simp [Refused]) rfl (by simp)) ?_
  refine ask (gives_renew 1 rfl (by simp [Refused, joined]) _ (by simp [joined]; rfl) (by simp [joined]; decide +kernel)) ?_
  refine ask (gives_audit (by simp [updated, joined])) ?_
  refine ask (gives_rotate ⟨by simp [updated, joined], Nat.one_lt_two⟩ (by simp [Clash, updated, joined, Slot.next, made]; decide +kernel)) ?_
  refine ask (gives_lookup (by simp [turnOf, updated, joined]) _ (by simp [turnOf, updated, joined, Slot.next]; rfl)) ?_
  refine ⟨_, rfl, ?_, rfl, _, _, _, rfl, ?_, ?_, ?_, ?_, fun z shown h => ?_⟩
  · simp [view, made, turnOf]; decide +kernel
  · simp [view, turnOf]; omega
  · simp [view, at_eq, turnOf, updated, joined, Slot.next, made, Answer.last, follow]; decide +kernel
  · simp [view, turnOf, updated, joined, Slot.next, made, Answer.history, Answer.rebuilt, follow, rebuild]
  · simp [view, View.Timely, turnOf]; omega
  · have := h.2.1
    simp [view, turnOf, updated, joined, Slot.next, made, Answer.history, Answer.rebuilt, follow, rebuild, z] at this
/-- The exception in `Correct` is exact: an accepted lookup ends at a vacant label. -/
theorem vacant {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd) (part shown)
    (g : Gen S F Sh C A) (e x a) (h : Accepts c H part shown g e x a) : g.at e (a.last c H x g.pk) = none := by
  cases a with
  | absent y => exact Option.map_eq_none_iff.1 h.2.2.2
  | present => obtain ⟨_, _, -, -, -, -, -, h⟩ := h.2.2; exact Option.map_eq_none_iff.1 h.2
/-- The attacker's budget counts each kind of call, and each family of oracles, apart. -/
theorem makes (a u l : ℕ) (q : Family → ℕ) : Attacker.Makes (do
    let _ ← call (Call.put true 1 1 0 0); let _ ← call (Call.audit []); let _ ← call (Call.lookup 0); let _ ← call (Call.lookup 0)
    let _ ← call (Call.rotate 0); let _ ← call (Call.pass (Sum.inl (Sum.inr (Arg.name 0)))); pure True : Att Bool Prop) a u l q ↔
    1 ≤ a ∧ 1 ≤ u ∧ 2 ≤ l ∧ 1 ≤ q .args := by
  simp only [Attacker.Makes, Law.Calls, call, Prog.bind_eq, Prog.bind, Prog.pure_eq, family]
  refine and_congr (by simp) (and_congr (by simp) (and_congr (by simp; omega) ⟨fun h => by simpa using h .args, fun h f => ?_⟩))
  cases f <;> simp [h]
end Anchored.Small

namespace Agreement.Small
/-- On the toy of Theorem 2 the premises of `Correct` hold, for a run with an insertion, a lookup, a rotation and a lookup. -/
theorem correct_run : (∀ k p, (Toy.lab.label k p).Injective) ∧ (free (Pk := Bool) (D := Unit) [id]).Apart ∧
    ∃ r ∈ (fixed ans (Toy.lab.real (mute Toy.lab.rel _) (record (emits (fun l => [l]) false Toy.honest) []))).support,
      (∀ x ∈ Backlog.proofs r.2, x.2 ≠ none) ∧ r.1.1.1 ∧ r.1.2.2.length = 4 ∧
      view false r.1.2.1 r.1.2.2 = (true, [(true, false)]) := by
  refine ⟨by decide, fun _ _ h => h id (.head _), ?_⟩
  let an : (q : Back ((Empty ⊕ Bool) ⊕ Empty) Bool (Says Bool Bool Bool) 2) → q.Reply (Hashes (fun _ => Unit) Bool Bool fun _ => Unit) Bool Bool Bool Bool
    | .pass c => ans c | .pub .. => true | .label _ _ x => !x | .key _ => some true | .prove .. => some false
  obtain ⟨a, h, q⟩ : Anchored.Runs an ((record Toy.honest []).serve (front (fun l => [l]) false) ⟨0, false, true, [], [], [], [], none⟩)
      fun a => a.1.1 ∧ a.1.2.length = 4 ∧ view false true a.1.2 = (true, [(true, false)]) := by
    refine Anchored.Small.ask (r := (some false, ⟨0, false, true, [(true, false)], [], [], [], none⟩)) (by rw [front, if_neg (by simp)]; rfl) ?_
    refine Anchored.Small.ask (r := (some (true, [false, true], some false), ⟨0, false, true, [(true, false)], [true, false], [], [], none⟩))
      (by rw [front, if_neg (by simp)]; rfl) ?_
    refine Anchored.Small.ask (r := (some (true, [(false, false)], [some false]), ⟨1, false, true, [(true, false)], [], [], [], none⟩))
      (by rw [front, dif_pos (by simp)]; rfl) ?_
    refine Anchored.Small.ask (r := (some (true, [false], some false), ⟨1, false, true, [(true, false)], [true], [], [], none⟩))
      (by rw [front, if_neg (by simp)]; rfl) ?_
    exact ⟨_, rfl, ⟨_, _, rfl, rfl, rfl, rfl, (true, true), by simp [Labelling.rel, Toy.lab]⟩, rfl, rfl⟩
  obtain ⟨r, hr, e⟩ := reach_record (g := an) (p := emits (fun l => [l]) false Toy.honest) (a := ((a.1.1, a.2.first), true, a.1.2))
    (Anchored.Gives.bind (a := true) rfl (Anchored.Gives.bind h rfl))
  refine ⟨r, real_reach _ _ (fun _ => (true, true)) _ an (fun q => ?_) (fun _ => rfl) (fun _ _ _ _ => by simp [mute, an]) _ _ _
    (emits_along (by simp) _) (fun _ ⟨_, _, i⟩ => nomatch i) (fun _ _ e => by cases e) r hr, fun x i => ?_, by rw [e]; exact q⟩
  · cases q <;> simp [answers, an, Made, Toy.lab, ans, unif]
  · obtain ⟨⟨q, y⟩, i, e⟩ := List.mem_filterMap.1 i
    have := (logged _ _ _ r hr _ i).resolve_left nofun
    cases q <;> cases e
    exact fun n => nomatch n.symm.trans this
end Agreement.Small
end Vrf.Transparency
