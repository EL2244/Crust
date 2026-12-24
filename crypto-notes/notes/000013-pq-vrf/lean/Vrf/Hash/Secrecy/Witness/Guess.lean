import Vrf.Hash.Secrecy.Guess
import Vrf.Hash.Secrecy.Witness.Pins
/-! # Pins and controls for guesses -/
noncomputable section
namespace Vrf.Hash.Secrecy.Witness
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
/-- A system whose outputs are predicted with q calls meets neither predicate at small errors. -/
def Predicted : Prop := ∀ (X : Type) (S : System X fun _ => Node) [Fintype S.Out] [Nonempty S.Out] (q : ℕ), Loses S q → ∀ δ ε : ℝ,
  (0 ≤ δ → Unguessed S S.predicts δ ε → 1 ≤ q * δ + 1 / 2 ^ 256 + ε) ∧ (OneGuess S (S.predicts 1) ε → 1 ≤ q / 2 ^ 128 + 1 / 2 ^ 256 + ε)
/-- With no call, a list of all 2^256 values holds the output of an honest table, also where the salts must differ. So the term
for guesses is needed. -/
def AllValues : Prop := ∀ (X : Type) (f : Point Table.Key Half Bool ↪ X), let S := Table.system f 0 1 true
  S.chance (rom X) (predictsOn S Apart (2 ^ 256)) (fun _ => pure ((Finset.univ : Finset Node).toList.map ((0, 0, true), ·))) = 1
/-- The goal and the two predicates, clause by clause. -/
def Goals : Prop := ∀ (X : Type) (S : System X fun _ => Node),
  predictsOn S (fun _ => True) = S.predicts ∧ (∀ C g l s, predictsOn S C g l s = (C s.1 ∧ ·) <$> S.predicts g l s) ∧
  (∀ win δ ε, Unguessed S win δ ε ↔ ∀ A (g q d h : ℕ), Plays Sum.isLeft q d h A →
    S.chance (rom X) (win g) A ≤ (2 * √(q * d * δ) + √(h * δ + g / 2 ^ 256)) ^ 2 + ε) ∧
  ∀ win ε, OneGuess S win ε ↔
    (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → S.chance (rom X) win A ≤ q / 2 ^ 128 + 1 / 2 ^ 256 + ε) ∧
    ∀ (A : Attacker S.Pub _ (Two (fun _ => Node) S.Reply) _) (q h : ℕ), A.Caps Sum.isLeft 1 q q h →
      S.chance (rom X) win A.shadow ≤ (2 * (q + h) / 2 ^ 64 + 1 / 2 ^ 128) ^ 2 + ε
/-- The claims reach all four systems at 2^40 keys of 2^20 slots, with corruption, and quantum guessers exist at each count. -/
def Reached : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (f : Point Table.Key Half Msg ↪ X),
  let s : ChainTree.Shape := ⟨10, 2 ^ 10, by decide, by decide⟩
  let C := chainSystem e s (2 ^ 40) true; let F := Forward.system s e (2 ^ 40); let T := Table.system f 20 (2 ^ 40) true
  (Guessed → (∃ ε ≤ (1 / 2 ^ 133 : ℝ), Unguessed C C.predicts (1 / 2 ^ 196) ε) ∧
    (∃ ε ≤ (1 / 2 ^ 132 : ℝ), Unguessed F F.predicts (1 / 2 ^ 195) ε) ∧
    (∃ ε ≤ (1 / 2 ^ 48 : ℝ), Unguessed T T.predicts (1 / 2 ^ 128) ε) ∧
    ∃ ε ≤ (1 / 2 ^ 133 : ℝ), Unguessed T (predictsOn T Apart) (1 / 2 ^ 128) ε) ∧
  (GuessPage → OneGuess C (C.predicts 1) (1 / 2 ^ 133) ∧ OneGuess F (F.predicts 1) (1 / 2 ^ 132) ∧
    OneGuess T (T.predicts 1) (1 / 2 ^ 133 + (2 ^ 40 : ℕ) ^ 2 / 2 ^ 129) ∧ OneGuess T (predictsOn T Apart 1) (1 / 2 ^ 133) ∧
    (2 * 2 ^ 40 / 2 ^ 64 + 1 / 2 ^ 128 : ℝ) ^ 2 + 1 / 2 ^ 132 ≤ 4.1 * (2 ^ 40) ^ 2 / 2 ^ 128) ∧
  ∀ (S : System X fun _ => Node) q d h, ∃ A : Attacker S.Pub _ (Two (fun _ : X => Node) S.Reply) (List (S.Entry × S.Out)),
    A.Caps Sum.isLeft 1 q d h

theorem predicted : Predicted := fun X S _ _ q l δ ε => by
  obtain ⟨A, c, w⟩ := l.1
  refine ⟨fun h0 h => ?_, fun h => w ▸ h.1 A q c⟩
  have := h A 1 0 0 q ((playsAll ..).1 A q c)
  rw [w, show 2 * √((0 : ℕ) * (0 : ℕ) * δ) = 0 by simp, zero_add, Real.sq_sqrt (by positivity)] at this
  simpa using this
theorem fixed_anyOf {X α : Type} {V : X → Type} {g : (x : X) → V x} {f : α → Prog X V Prop} {P : α → Prop}
    (h : ∀ a, fixed g (f a) = .pure (P a)) (l : List α) : fixed g (anyOf l f) = .pure (∃ a ∈ l, P a) := by
  induction l with
  | nil => exact congrArg PMF.pure (by simp)
  | cons a l ih =>
    rw [Core.Proof.anyOf_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]
    exact congrArg PMF.pure (by simp)
theorem mem_all {α : Type} (a : α) (y : Node) : (a, y) ∈ ((Finset.univ : Finset Node).toList.map (a, ·)).take (2 ^ 256) := by
  have m : y ∈ (Finset.univ : Finset Node).toList := by simp
  have c : (Finset.univ : Finset Node).toList.length = 2 ^ 256 := by
    rw [Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card, card_node]
  generalize (Finset.univ : Finset Node).toList = l at m c
  rw [← c, List.take_of_length_le (List.length_map _).le]
  exact List.mem_map_of_mem m
theorem allValues : AllValues := fun X f => by
  intro S
  rw [System.chance, Env.Pr, rom, Env.law_random, lazy_of_fixed _ (p' := pure True) fun g => from_seed (start_slot f g) fun x => ?_]
  · simp [lazy_pure]
  refine (Hop.fixed_map ..).trans ((congrArg _ (fixed_anyOf (fun _ => rfl) _)).trans ((PMF.pure_map ..).trans (congrArg _ (eq_true ?_))))
  refine ⟨fun _ _ _ => Subsingleton.elim .., ((0, 0, true), ?y), ?_, ⟨by simp [S, System.Opened, System.acts], by simp⟩, ?h⟩
  case h => dsimp only; exact rfl
  exact mem_all ..
theorem reached : Reached := fun X Msg e f => by
  refine ⟨fun h => ⟨⟨_, by rw [pow_succ 2 256]; norm_num, (h.1 X Msg e _ _ _).1 true (by norm_num)⟩,
    ⟨_, by rw [pow_succ 2 256]; norm_num, (h.1 X Msg e _ _ _).2 (by norm_num)⟩,
    ⟨_, by rw [pow_succ 2 256]; norm_num, (h.2 X Msg f 20 _ true (by decide) (by norm_num)).1⟩,
    ⟨_, by rw [pow_succ 2 256]; norm_num, (h.2 X Msg f 20 _ true (by decide) (by norm_num)).2⟩⟩, fun h => ?_, fun S q d h => ?_⟩
  · have a := h.1 X Msg e ⟨10, 2 ^ 10, by decide, by decide⟩ (2 ^ 40) true (by norm_num) le_rfl
    have b := h.2.1 X Msg f 20 (2 ^ 40) true le_rfl le_rfl
    exact ⟨a.1, a.2, b.1, b.2, h.2.2 _ (by norm_num)⟩
  obtain ⟨A, c, -⟩ := (playsAll _ _ _ (Two (fun _ : X => Node) S.Reply) Sum.isLeft).1
    (fun _ : S.Pub => pure ([] : List (S.Entry × S.Out))) 0 fun _ => trivial
  exact ⟨A, c.1, fun i => (c.2 i).mono (fun _ u => u) q.zero_le d.zero_le h.zero_le⟩
theorem guessPins : Predicted ∧ AllValues ∧ Goals ∧ Reached :=
  ⟨predicted, allValues, fun _ _ => ⟨predictsOn_true, fun _ _ _ _ => rfl, fun _ _ _ => .rfl, fun _ _ => .rfl⟩, reached⟩
end Vrf.Hash.Secrecy.Witness
