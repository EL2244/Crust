import ShannonKEM.Bridge.Decapsulation
import ShannonKEM.Bridge.Programs
import ShannonKEM.ClassicalSecurity.MasterSeed
/-!
# The game for one key is a case of the general game

An attacker becomes an attacker of the general game with one more gate. She then has the same
oracles and the same input, and so accepts with the same probability.
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge
open Classical Sum Function Params MasterSeedStep
open Transform (Attacker DecapsAnswer)
variable {P : Params} [Transform.KeyLength] (length : P.keyLength = keyBits) {S h d : ℕ}
attribute [local irreducible] Scheme.Parameters.keyVectors avg

/-- The attacker's oracles, from those of the general game. -/
def oraclesOf (H : P.Hash) (D : Unit → Bits (Layout P) → Bits DecapsAnswer) :
    (P.attackerQueries h d).Oracles
  | .hash, q => H q
  | .decaps, ct => D () (fun p => ct (position p)) ∘ answerPosition length

theorem steps_to_attacker {W ι : Type} (output : Unit → W)
    (steps : List (Step (P.attackerQueries h d) W)) (σ : W → ι) (h' : ℕ) :
    ∃ A : Attacker P.m Empty Unit (Layout P) Unit ι, A.cost h h' d ≤
    (steps.map Step.cost).sum ∧ ∀ H G D x m, A.run H G D x m =
    (steps.foldl (Step.run (oraclesOf length H D)) ⟨x ∘ σ, m⟩).wires ∘ output := by
  induction steps generalizing ι with
  | nil => exact ⟨.out (σ ∘ output), Nat.le_refl _, fun _ _ _ _ _ => rfl⟩
  | cons step steps ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, Nat.add_comm step.cost]
    cases step with
    | gate op a b result =>
      obtain ⟨A, cost, run⟩ := ih (extend (fun () => result) (fun _ => none) (some ∘ σ))
      exact ⟨.gate op (σ a) (σ b) A, Nat.add_le_add_right cost _, fun _ _ _ _ _ => by
        rw [Attacker.run, run, comp_extend]; rfl⟩
    | @load memory address n word =>
      obtain ⟨A, cost, run⟩ := ih (extend word inl (inr ∘ σ))
      refine ⟨.load memory (address.map σ) n A, Nat.add_le_add cost (by simp [Step.cost]),
        fun _ _ _ _ _ => ?_⟩
      rw [Attacker.run, run, comp_extend, List.map_map]; rfl
    | store memory address word =>
      obtain ⟨A, cost, run⟩ := ih σ
      refine ⟨.store memory (address.map σ) (word.map σ) A,
        Nat.add_le_add cost (by simp [Step.cost]), ?_⟩
      simp only [Attacker.run, run, List.map_map, Step.run, update_memory, implies_true]
    | ask k query answer =>
      cases k with
      | hash =>
        obtain ⟨A, cost, run⟩ := ih (ι := Fin 1088 ⊕ ι) (extend answer inl (inr ∘ σ))
        refine ⟨.hash (σ ∘ query) A, Nat.add_le_add_right cost _,
          fun _ _ _ _ _ => (run ..).trans ?_⟩
        rw [comp_extend]; rfl
      | decaps =>
        obtain ⟨A, cost, run⟩ := ih (ι := DecapsAnswer ⊕ ι)
          (extend answer (fun p => inl (answerPosition length p)) (inr ∘ σ))
        refine ⟨.dec () (fun p => σ (query (position p))) A, Nat.add_le_add_right cost _,
          fun _ _ _ _ _ => (run ..).trans ?_⟩
        rw [comp_extend]; rfl

theorem to_attacker {In ι : Type} (E : ClassicalProgram (P.attackerQueries h d) In Unit)
    (σ : In → ι) (i : ι) (h' : ℕ) : ∃ A : Attacker P.m Empty Unit (Layout P) Unit ι, A.cost h h' d ≤
    E.cost + 1 ∧ ∀ H G D x, A.run H G D x (fun _ => []) = E.run (oraclesOf length H D) (x ∘ σ) := by
  obtain ⟨A, cost, run⟩ := steps_to_attacker length E.output E.steps (some ∘ σ ⧺ fun _ => none) h'
  refine ⟨.gate (fun _ _ => 0) i i A, Nat.succ_le_succ cost, fun H G D x => ?_⟩
  rw [Attacker.run, run, Sum.comp_elim]
  rfl

omit [Transform.KeyLength] in
/-- The three strings from which the general game derives a key are parts of one uniform block. -/
theorem cast_draws {G A B B' C : Type} [Finite G] [Nonempty G] [Finite A] [Nonempty A] [Finite B]
    [Nonempty B] [Finite B'] [Nonempty B'] [Finite C] [Nonempty C] {f : G → (a b z : Fin 1 → Seed) →
    A → B → C → ℚ} {g : Bits (Fin 1088) → C → A → B' → ℝ} (e : B → B') (uniform : law e = unif B')
    (same : ∀ long master w fresh H, (f long (fun _ => slice (bitAt master) 0)
    (fun _ => slice (bitAt master) 320) (fun _ => slice (bitAt master) 640) w fresh H : ℝ) =
    g master H w (e fresh)) : ((avg fun long => avg fun a => avg fun b => avg fun z => avg fun w =>
    avg fun fresh => avg fun H => f long a b z w fresh H : ℚ) : ℝ) = (unif _).ex fun master =>
    (unif C).ex fun H => (unif A).ex fun w => (unif B').ex (g master H w) := by
  let parts (master : Bits (Fin 1088)) : (Fin 1 → Seed) × (Fin 1 → Seed) × (Fin 1 → Seed) :=
    (fun _ i => master ⟨0 + i, by omega⟩, fun _ i => master ⟨320 + i, by omega⟩,
      fun _ i => master ⟨640 + i, by omega⟩)
  have parts_uniform : law parts = unif _ := law_of_surjective (Ω := Bits (Fin 1088))
      { toFun := parts, map_zero' := rfl, map_add' := fun _ _ => rfl } fun (a, b, z) =>
      ⟨fun i => if i.1 < 320 then bitAt (a 0) i else if i.1 < 640 then bitAt (b 0)
      (i - 320) else bitAt (z 0) (i - 640), by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext u i <;> obtain rfl := Fin.eq_zero u
      · exact (ite_eq_left (show 0 + i.1 < 320 by omega)).trans (by simp)
      · exact (ite_eq_right (show ¬ 320 + i.1 < 320 by omega)).trans
          ((ite_eq_left (show 320 + i.1 < 640 by omega)).trans (by simp))
      · exact (ite_eq_right (show ¬ 640 + i.1 < 320 by omega)).trans
          ((ite_eq_right (show ¬ 640 + i.1 < 640 by omega)).trans (by simp))⟩
  have drawn (φ : (a b z : Fin 1 → Seed) → ℝ) :
      ((unif _).ex fun a => (unif _).ex fun b => (unif _).ex fun z => φ a b z) =
        (unif (Bits (Fin 1088))).ex fun master => φ (fun _ => slice (bitAt master) 0)
          (fun _ => slice (bitAt master) 320) fun _ => slice (bitAt master) 640 := by
    have := ex_unif_comp parts_uniform fun p => φ p.1 p.2.1 p.2.2
    simp only [ex_unif_pair] at this
    refine this.symm.trans (Law.ex_congr _ fun master => ?_)
    congr 1 <;> funext u i <;> rw [slice, bitAt_of_lt master (by omega)]
  simp only [cast_avg, drawn, same, Law.ex_const]
  refine Law.ex_congr _ fun master => ?_
  rw [Law.ex_comm (unif C)]
  refine Law.ex_congr _ fun w => ?_
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun H => ex_unif_comp uniform _

variable [Scheme.Coding] (X : P.Implementation)

/-- Where the general game puts each bit of the attacker's input. -/
def challengePosition : P.Challenge S → (general P).AttackerInput 1 S
  | inl i => inl (inl (0, i))
  | inr (inl i) => inr (0, i)
  | inr (inr (s, inl i)) => inl (inr (s, inl (layout i)))
  | inr (inr (s, inr i)) => inl (inr (s, inr (Fin.cast length i)))

section
variable (same : SameDecoder X) (H : P.Hash) (sk : P.SecretKey) (x : Fin S → P.Point)
  {seed : Seed} {blocks : Fin (dimensions P).keyBlocks → Bits (Fin 1088)} (hseed : seed = sk.seed)
  (key : (dimensions P).keyVectors blocks = sk.vectors) {y : (general P).Pk → Bit} (hy : y =
  (general P).publicKey ((general P).matrix H seed) blocks) {ct : Fin S → (general P).Ciphertext →
  Bit} (hct : ct = fun s => (general P).encryptWith H seed y ((general P).coins H seed (x s)) (x s))
include same hseed key hy hct

theorem oracles_eq : oraclesOf (h := h) (d := d) length H
    (fun _ c => (general P).decapsOracle (digestOf X) H seed blocks sk.ζ
    (∃ s, (0 : Fin 1) = 0 ∧ ct s = (digestOf X).relabel seed y c) ((digestOf X).relabel seed y c)) =
    X.oracles H sk fun s => (X.encaps H (publicKey H sk) (x s)).1 := by
  subst hseed
  obtain rfl := hy.trans (publicKey_eq H key)
  obtain rfl := hct.trans (funext fun s => encrypt_eq H same.toSameCode (publicKey H sk) (x s))
  funext k q
  cases k with
  | hash => rfl
  | decaps =>
    refine (congrArg (fun c => (general P).decapsOracle (digestOf X) H sk.seed blocks sk.ζ (∃ s,
      (0 : Fin 1) = 0 ∧ encrypt H (publicKey H sk) (x s) ∘ position = c) c ∘ answerPosition length)
      (relabel_eq X (publicKey H sk) q)).trans ?_
    refine oracle_of_parts H length (general P) _ _ (X.derive H (publicKey H sk) · (X.relabel
      (publicKey H sk) q)) (publicKey_eq H key) (exists_congr fun s => ?_) (check_eq X H same key _)
      fun k => sharedKey_eq X H length (publicKey H sk) k _
    refine (and_iff_right rfl).trans (comp_position_inj.trans ⟨fun e => ?_, fun e => ?_⟩)
    · exact (congrArg _ e).trans (Correctness.relabel_relabel X _ q)
    · exact (Correctness.relabel_relabel X (publicKey H sk) _).symm.trans (congrArg _ e)

theorem challenge_eq (real : Bool) {_ : Decidable (real = true)} (fresh : Fin S →
    Transform.SharedKey) : (Sum.elim (Sum.elim (fun p => Sum.elim seed y p.2) fun p => Sum.elim
    ((digestOf X).relabel seed y (ct p.1)) (if real = true then (general P).sharedKey (digestOf X)
    H seed y (Transform.first40 ((general P).coins H seed (x p.1) 0)) (ct p.1) else fresh p.1) p.2)
    fun p => sk.ζ p.2 : (general P).AttackerInput 1 S → Bit) ∘ challengePosition length =
    challenge X real H sk x fun s => fresh s ∘ Fin.cast length := by
  subst hseed
  obtain rfl := hy.trans (publicKey_eq H key)
  obtain rfl := hct.trans (funext fun s => encrypt_eq H same.toSameCode (publicKey H sk) (x s))
  funext p
  rcases p with i | i | ⟨s, i | i⟩
  · rfl
  · rfl
  · exact (congrFun (relabel_eq X (publicKey H sk) _) (layout i)).trans
      (congrFun (comp_position_layout _) i)
  · cases real with
    | false => exact congrFun (ite_eq_right Bool.false_ne_true) _
    | true =>
      refine (congrFun (ite_eq_left rfl) _).trans
        ((congrFun (sharedKey_eq X H length (publicKey H sk) _ _) i).trans ?_)
      exact congrArg (X.derive H _ · _ i) (preKey_eq H (publicKey H sk) (x s))

end

theorem ccaGame_eq (same : SameDecoder X) (E : ClassicalProgram (P.attackerQueries h d)
    (P.Challenge S) Unit) (real : Bool) : ((general P).ccaGame (B := Empty) (K := Unit) (U := 1)
    (S := S) (fun _ => digestOf X) (n := (dimensions P).keyBlocks) id (fun _ => 0) (fun _ => 0)
    (fun H _ D y => ind (E.run (oraclesOf length H D) (y ∘ challengePosition length) () = 1))
    (real = true) : ℝ) = expandedGame X E real := by
  have accepts {O O' y y'} (hO : O = O') (hy : y = y') :
      (ind (E.run O y () = 1) : ℝ) = E.accepts O' y' := by
    subst hO hy
    exact cast_ind _
  unfold Transform.Encryption.ccaGame expandedGame keyedGame
  refine cast_draws (fun (fresh : Fin S → Transform.SharedKey) s => fresh s ∘ Fin.cast length)
    (law_bijective (bijective_iff_has_inverse.2
      ⟨fun random s => random s ∘ Fin.cast length.symm, fun _ => rfl, fun _ => rfl⟩))
    fun _ master x fresh H => accepts ?_ ?_
  · exact oracles_eq length X same H (expand H master) x (seed_eq H master)
      (keyVectors_eq H same.weight master) rfl rfl
  · exact challenge_eq length X same H (expand H master) x (seed_eq H master)
      (keyVectors_eq H same.weight master) rfl rfl real fresh

end ShannonKEM.KEM.Bridge
