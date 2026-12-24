import Vrf.Combiner.Proof.Halves
import Vrf.Combiner.Proof.Audit
import Vrf.Core.Proof.Unique
import Vrf.Qrom.Proof.Normal.Listed
import Vrf.Qrom.Proof.Normal.Untested
import Vrf.Qrom.Proof.Normal.Cases
/-! # Secrecy from either side -/
noncomputable section
namespace Vrf.Combiner
open Classical Vrf.Core Vrf.Core.Proof Vrf.Qrom Function System
open Common hiding right
open Quantum (Tabled Code)
variable {Q X Y : Type} {R : Q → Type} {S T : Scheme Q R} (N : Naming S.toVerifier T.toVerifier X) (n : ℕ) (μ : PMF Y) (s : Total S) (t : Total T)

theorem hashed_eq (E ν A) : (owners (hybrid N Y) n).pseudorandom E ν A = (Normal.hashed (owners (pair N) n) Y id (names N n)).pseudorandom E ν A :=
  let O := owners (hybrid N Y) n
  (Normal.recoded (Normal.hashed (owners (pair N) n) Y id (names N n)) (start := O.start) (act := O.act) (done := O.done) (peek := O.peek)
    (by simp only [O, left, via_map, via_each]) (by funext k a s; cases a <;> simp only [O, left, via_map, via_pure])
    (by funext a r; cases a <;> rfl) (by funext k p; exact p.elim) E ν).2 A
theorem eitherUnpredictable : EitherUnpredictable := by
  intro Q X Y R S T N n E μ s t A hE
  suffices h : _ from ⟨le_trans h (toFirst_le s t hE _), le_trans h (toSecond_le s t hE _)⟩
  refine sub_le_iff_le_add.2 ?_
  · rw [hashed_eq]
    refine ((Normal.listed _ _ _ _ _ _ (Normal.scheme.valued (pair N) _ fun _ _ _ =>
      Hop.noDraw_bind (s ..).1 fun _ => Hop.noDraw_bind (t ..).1 fun _ => trivial) id (names N n) μ E hE).2.1 A).trans (le_of_eq ?_)
    dsimp only
    rw [(Normal.untested_holds _ _ _ _ E (fun _ _ => pure true) _ hE rfl fun g k c u => ?_).1]; · rfl
    simp only [fx_map, fx_bind, Hop.fixed_eval _ (s ..).1, Hop.fixed_eval _ (t ..).1, PMF.pure_bind, fx_pure, PMF.pure_map]
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (leaves_eval g (s (k c.1).1 (u c.1).1.1 (N.a (N.id (k c.1), c.2))).1 (s ..).2)
    obtain ⟨y', e'⟩ := Option.ne_none_iff_exists'.1 (leaves_eval g (t (k c.1).2 (u c.1).1.2 (N.b (N.id (k c.1), c.2))).1 (t ..).2)
    rw [e, e']; rfl
theorem free {α M : Type} {V : M → Type} {m : Q ⊕ M → Bool} (h : ∀ x, m (.inl x) = false) (p : Prog Q R α) : Law.Calls m (left (R' := V) p) 0 := by
  induction p with
  | ret => trivial
  | draw l f ih => exact fun b _ => ih b
  | ask z f ih => exact ⟨(congrArg _ (h z)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩
theorem run_calls {I J A B α β : Type} {RA : A → Type} {RB : B → Type} (c : Code I RA α J RB β) {o o' q p} (hp : ∀ i, Law.Calls o (p i) q)
    (h₁ : ∀ j, Law.Calls o' (c.first j) 0) (h₂ : ∀ x u, Law.Calls o' (c.host x u) (1 * (o x).toNat)) (h₃ : ∀ a u, Law.Calls o' (c.last a u) 0) (j) :
    Law.Calls o' (c.run p j) q :=
  Hop.calls_le (h₁ j) (fun _ => Hop.calls_add (Normal.calls_serve (hp _) h₂ _) fun _ => h₃ ..) (by simp)
theorem guesser_calls (A q) (hA : ∀ k, Law.Calls Normal.onHash (A k) q) (k) : Law.Calls (guessed _) (guesser N n μ s t A k) q := by
  unfold guesser
  refine run_calls _ (o := guessed _) (fun k => ?_) (fun _ => by trivial) ?_ (fun _ _ => by trivial) k
  · refine one_mul q ▸ Normal.guesser_calls _ _ _ μ _ 1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) _ q k
      (one_mul q ▸ Hop.calls_via (hA k) ?_)
    rintro ((x | z) | c | e) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rintro (x | e | (a | g) | (p | c) | g) u
    on_goal 7 => exact Hop.calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
    on_goal 6 => trivial
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem halves_calls (A q) (hA : ∀ k, Law.Calls Normal.onHash (A k) q) : let B := guesser N n μ s t A
    (∀ k, Law.Calls (guessed _) ((toFirst N n).run B k) q) ∧ ∀ k, Law.Calls (guessed _) ((toSecond N n).run B k) q := by
  constructor <;> refine run_calls _ (guesser_calls N n μ s t A q hA) (fun _ => Law.calls_map.2 (free (fun _ => rfl) _)) ?_ fun _ _ => trivial
  all_goals rintro (z | e | ((⟨i, x, a⟩ | i) | e) | p) u
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Hop.calls_add (n := 0) (m := 0 + 0) ⟨le_rfl, fun _ => trivial⟩ fun _ => Hop.calls_add (free (fun _ => rfl) _) fun _ => trivial
  · exact Hop.calls_add (n := 0) (m := 0 + 0) ⟨le_rfl, fun _ => trivial⟩ fun _ => Hop.calls_add (free (fun _ => rfl) _) fun _ => trivial
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact p.elim
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Hop.calls_add (m := 0) (free (fun _ => rfl) _) fun _ => ⟨le_rfl, fun _ => trivial⟩
  · exact Hop.calls_add (m := 0) (free (fun _ => rfl) _) fun _ => ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact p.elim
theorem eitherPseudorandom : EitherPseudorandom := fun Q X Y R S T N n E μ s t A hE q ε h0 hA =>
  have u := eitherUnpredictable Q X Y R S T N n E μ s t A hE; have c := halves_calls N n μ s t A q hA
  ⟨fun η h => u.1.trans (foretells_le s hE _ q c.1 η ε h0 h), fun η h => u.2.trans (foretells_le t hE _ q c.2 η ε h0 h)⟩
theorem eitherSimulated : EitherSimulated := fun Q X Y R S T N n E μ s t A hE q ε h0 hA =>
  have u := eitherUnpredictable Q X Y R S T N n E μ s t A hE; have c := halves_calls N n μ s t A q hA
  ⟨fun η M h => u.1.trans (foretells_delta s hE _ q c.1 η M ε h0 h), fun η M h => u.2.trans (foretells_delta t hE _ q c.2 η M ε h0 h)⟩
end Vrf.Combiner
