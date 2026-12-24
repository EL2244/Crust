import ShannonKEM.ManyKeys.SquareRoots
import ShannonKEM.ManyKeys.Views
/-!
# The bound for many keys

The attacker becomes an attacker of the general game, where the master seeds do not occur. She notices
the difference only if she hashes one of them.
-/
noncomputable section
namespace ShannonKEM.KEM.ManyKeys
open Classical Sum Function Params Bridge
open Transform (Attacker DecapsAnswer)
variable {P : Params} {U S h d : ℕ}
attribute [local irreducible] Scheme.Parameters.keyVectors avg

theorem seeds_are_hidden (positive : 0 < h) (E : P.ManyKeyAttacker U S h d) (master : Blocks U)
    (w : World P U S) :
    (unif (Seeds U)).pr (fun s₀ => Injective s₀ ∧ ¬ ((plant s₀ master w).Accepts E ↔ w.Accepts E)) ≤
      U * (1 / 2 ^ 384 / h * E.cost) := by
  let start : State (_ ⊕ E.Wire) :=
    .start (uncurry w.user ⧺ uncurry fun s => w.ciphertext s ⧺ w.challenge s)
  let Guessed (s : MasterSeed) := ⟨none, masterInput s⟩ ∈ queriesOf w.oracles E.steps start
  have one (u : Fin U) : (unif (Seeds U)).pr (fun s₀ => Guessed (s₀ u)) ≤ 1 / 2 ^ 384 / h * E.cost := by
    rw [unif_pi fun _ : Fin U => MasterSeed]
    exact (Law.ex_pi_apply (fun _ : Fin U => unif MasterSeed) u _).trans_le
      (pr_asked_le (I := P.manyKeyQueries U h d) w.oracles _ none masterInput (by positivity)
        (pr_masterInput_le · positive) E.steps start)
  refine (Law.pr_mono _ fun s₀ noticed => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ one).trans_eq (by rw [Fintype.card_fin]))
  by_contra unguessed
  have same := (same_run w.oracles (plant s₀ master w).oracles E.steps start (by
    rintro ⟨_ | u, q⟩ asked -
    · exact (extend_apply' _ _ _ (by rintro ⟨u, rfl⟩; exact unguessed ⟨u, asked⟩)).symm
    · rfl)).1
  exact noticed.2 (iff_of_eq (congrArg (fun s : State _ => s.wires (E.output ()) = 1) same.symm))

section
variable [Transform.KeyLength] (length : P.keyLength = keyBits)

theorem steps_to_general {W ι : Type} (output : Unit → W)
    (steps : List (Step (P.manyKeyQueries U h d) W)) (σ : W → ι) (h' : ℕ) :
    ∃ A : Attacker P.m Empty (Fin U) (Layout P) Unit ι, A.cost h h' d ≤ (steps.map Step.cost).sum ∧
      ∀ (v : SchemeView P U S) long x m, A.run v.H long v.oracle x m =
        (steps.foldl (Step.run (worldOf length v).oracles) ⟨x ∘ σ, m⟩).wires ∘ output := by
  induction steps generalizing ι with
  | nil => exact ⟨.out (σ ∘ output), le_rfl, fun _ _ _ _ => rfl⟩
  | cons step steps ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, Nat.add_comm step.cost]
    cases step with
    | gate op a b result =>
      obtain ⟨A, cost, run⟩ := ih (extend (fun () => result) (fun _ => none) (some ∘ σ))
      exact ⟨.gate op (σ a) (σ b) A, Nat.add_le_add_right cost _, fun _ _ _ _ => by
        rw [Attacker.run, run, Bridge.comp_extend]; rfl⟩
    | @load memory address n word =>
      obtain ⟨A, cost, run⟩ := ih (extend word inl (inr ∘ σ))
      refine ⟨.load memory (address.map σ) n A, Nat.add_le_add cost (by simp [Step.cost]),
        fun _ _ _ _ => ?_⟩
      rw [Attacker.run, run, Bridge.comp_extend, List.map_map]; rfl
    | store memory address word =>
      obtain ⟨A, cost, run⟩ := ih σ
      refine ⟨.store memory (address.map σ) (word.map σ) A,
        Nat.add_le_add cost (by simp [Step.cost]), ?_⟩
      simp only [Attacker.run, run, List.map_map, Step.run, update_memory, implies_true]
    | ask k query answer =>
      cases k with
      | none =>
        obtain ⟨A, cost, run⟩ := ih (ι := Fin 1088 ⊕ ι) (extend answer inl (inr ∘ σ))
        refine ⟨.hash (σ ∘ query) A, Nat.add_le_add_right cost _, fun _ _ _ _ => (run ..).trans ?_⟩
        rw [Bridge.comp_extend]; rfl
      | some u =>
        obtain ⟨A, cost, run⟩ := ih (ι := DecapsAnswer ⊕ ι)
          (extend answer (fun p => inl (answerPosition length p)) (inr ∘ σ))
        refine ⟨.dec u (fun p => σ (query (position p))) A, Nat.add_le_add_right cost _,
          fun _ _ _ _ => (run ..).trans ?_⟩
        rw [Bridge.comp_extend]; rfl

theorem to_general (E : P.ManyKeyAttacker U S h d) (h' : ℕ) :
    ∃ A : Attacker P.m Empty (Fin U) (Layout P) Unit _, A.cost h h' d ≤ E.cost + 2 ∧
      ∀ (v : SchemeView P U S) long,
        A.run v.H long v.oracle v.input (fun _ => []) () = 1 ↔ (worldOf length v).Accepts E := by
  let place : Fin U × (P.KeyPosition ⊕ Fin 320) ⊕ Fin S × (P.CiphertextPosition ⊕ Fin P.keyLength) →
      (Fin U × P.KeyPosition ⊕ Fin S × (Layout P ⊕ Fin keyBits)) ⊕ Fin U × Fin 320
    | inl (u, inl i) => inl (inl (u, i))
    | inl (u, inr i) => inr (u, i)
    | inr (s, inl i) => inl (inr (s, inl (layout i)))
    | inr (s, inr i) => inl (inr (s, inr (Fin.cast length i)))
  obtain ⟨A, cost, run⟩ := steps_to_general (S := S) length E.output E.steps
    (inr ∘ place ⧺ fun _ => inl (0 : Fin 1)) h'
  refine ⟨.load [] [] 1 A, Nat.add_le_add_right cost 2, fun v long => ?_⟩
  rw [Attacker.run, run]
  refine iff_of_eq (congrArg (fun x => (E.steps.foldl (Step.run (worldOf length v).oracles)
    ⟨x, fun _ => []⟩).wires (E.output ()) = 1) (funext ?_))
  rintro ((⟨u, i | i⟩ | ⟨s, i | i⟩) | _) <;> rfl

end

theorem exists_keyLength (range : 256 ≤ P.keyLength ∧ P.keyLength ≤ 384) :
    ∃ _ : Transform.KeyLength, P.keyLength = keyBits :=
  ⟨⟨P.keyLength - 256, by omega⟩, show _ = 256 + (P.keyLength - 256) by omega⟩

/-- **The general bound of Theorem 18.1(a)**, from its form in `ClassicalSecurity.lean`. -/
theorem generalBound {L : ManyKeyLevel} {Y : ParameterSet} (proved : Proved L Y) : L.GeneralBound := by
  intro WA rangeA WB rangeB hardA hardB U S hS X recipient h d hh price E
  obtain ⟨⟨room, key⟩, -, ⟨-, overhead, perCiphertext, perKey⟩, gates, queries⟩ := proved.numbers
  obtain ⟨rangeA, hardA⟩ := proved.hard rangeA hardA
  obtain ⟨rangeB, hardB⟩ := proved.hard rangeB hardB
  obtain ⟨_, length⟩ := exists_keyLength key
  obtain ⟨_, admissible, same⟩ := exists_coding proved.theorems room X
  have nonneg := perStep_nonneg L WA WB U U S h
  -- The master seeds change the game very little.
  refine advantage_le X recipient proved.fits (.of_bounds proved.theorems.messages_are_decodable)
    (by positivity) _ (fun _ _ w => w.Accepts E) (fun _ _ => ?_) (seeds_are_hidden (by omega) E)
  -- The attacker becomes one of the general game.
  obtain ⟨A, cost, run⟩ := to_general length E (2 * Nat.card Empty + 2 ^ 12)
  have charge : Y.encryptionGates + 2 ^ 20 + Y.encryptionQueries * h + 1 + (L.params.digestGates + 2) +
      2 * Nat.card (Fin 1088 ⊕ (Fin L.params.ℓB × (Fin L.params.k ⊕ Fin L.params.ℓA) ⊕
        Fin L.params.fill) ⊕ Fin 0) + 3 * h ≤ d := by
    simp only [ManyKeyLevel.price, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, gates,
      queries] at price ⊢
    omega
  let T := E.cost + 2 + 2 ^ Y.constants.lgG + S * (2 ^ Y.constants.s + (L.params.digestGates + 2) + h) +
    U * 2 ^ Y.constants.u
  have total : T ≤ L.totalCost U S E.cost h := by
    simp only [T, ManyKeyLevel.totalCost, ← add_assoc]
    gcongr
  -- The bound holds for all weights `p`, and the best ones give the square roots.
  refine (proved.le_perStep (T := T) (h := h) (by omega) (by positivity) fun p => ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 total) nonneg) le_rfl)
  -- The security argument enters here: this is the first half of `classical_security`.
  have bound := ((proved.theorems.secure admissible).1 WA WB p rangeA rangeB ⟨hardA, hardB⟩ 0 Empty
    (fun _ => digestOf X) U S recipient (Fin U) id h _ _ _ d _ A hh le_rfl
    ((proved.theorems.encryption_circuit admissible).1 0 _)
    ((Specification.specified_digest _ (general L.params) Empty _).2 _ _ _ (digestCost X)) charge
    cost).trans_eq (ite_eq_left hS)
  have game (real) := ccaGame_eq_viewPr (n := (dimensions L.params).keyBlocks) (general L.params)
    (digestOf X) id recipient real A _ run
  refine (drawn_advantage_le length X same recipient (fun _ w => w.Accepts E)
    (ε := T * (dimensions L.params).advantagePerStep Y.constants p WA WB U U S h + S * S / 2 ^ 318)
    fun _ => (congrArg₂ (fun a b => |a - b|) (game True) (game False)).ge.trans bound).trans_eq ?_
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, sq]

end ShannonKEM.KEM.ManyKeys
