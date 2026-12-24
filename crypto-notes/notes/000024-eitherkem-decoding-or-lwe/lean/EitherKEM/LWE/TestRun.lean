import EitherKEM.LWE.TestHash
import EitherKEM.Programs.Puncturing
import Shared.Complexity.Bits.Renaming
/-!
# One run of the attacker, as a program (Step 6 of Theorem 11.5)

The program is given the blocks of the matrix, the public key and the core ciphertexts of the challenges. It prepares
the attacker's input and runs her, punctured. A decapsulation query costs it little more than one encryption.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum ShannonKEM.KEM Circuits
open ShannonKEM (Bits)
open Complexity (IsProj Faithful len)
variable {L : Level} [L.Listed] (X : L.Implementation) {J : ℕ} (B : L.LWEAttacker J)

/-! ## The routines -/

section
variable {S Y : Type} [Wired S] [Wired Y] {H : randomFunction.Oracles → S → L.Hash}
  {Γ : randomFunction.Oracles → S → Pads L} {pk : S → Bits L.KeyPosition₂}

/-- One look-up decides whether a string belongs to one of the `chosen` challenges. -/
theorem routine_among [Faithful Y] (few : J ≤ 2 ^ 20) (chosen : Fin J → Prop) {address : S → Fin J → Y}
    [∀ s y, Decidable (∃ c, chosen c ∧ address s c = y)] (h : IsProj address) :
    Routine randomFunction (fun _ s y => decide (∃ c, chosen c ∧ address s c = y)) (.table (2 ^ 20) (len Y)) :=
  ((Routine.member (address := fun s (c : Subtype chosen) => address s c) fun c => isProj_at h c.1).mono
    (d := .table (2 ^ 20) (len Y)) ⟨le_rfl, le_rfl, le_rfl,
      Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by rwa [Fintype.card_fin]))⟩).congr
    fun _ _ _ => by simp

theorem routine_relabel (h : IsProj pk) : Routine randomFunction (fun _ s => X.relabel (pk s)) (.gates (2 ^ 33)) :=
  .circuit (f := fun s => X.relabel (pk s))
    ((hasCirc_relabel Level.Listed.mem X).comp_proj ((h.comp IsProj.id.fst).prodMk IsProj.id.snd) :)

theorem routine_fromTag (hΓ : Routine randomFunction Γ { hashes := 1 }) :
    Routine randomFunction (fun R s => fromTag (Γ R s)) { steps := 400, hashes := 1 } := by
  have core := IsProj.id (α := Core L)
  have tag := isProj_comp core (inr ∘ inl)
  have given := Routine.input (I := randomFunction) (S := S) (X := Core L)
  have pad := hΓ.comp (given.proj ((isProj_comp core inl).sumElim (isProj_comp tag (Fin.castLE (by decide)))))
  have message := ((given.proj (isProj_comp tag (messagePlace (L := L)))).prodMk pad).map
    ((IsProj.id.fst.hasCirc (s := 0)).add (IsProj.id.snd.hasCirc (s := 0)))
  have point := ((given.proj (isProj_comp core inl)).prodMk message).proj (IsProj.id.fst.sumElim IsProj.id.snd)
  exact (point.mono (by cost_at L)).congr fun _ _ _ => rfl

/-- Given a candidate for the salt and the message, encrypt it and compare. -/
theorem hashCircuit_check (ζ : Seed) :
    HashCircuit (fun (H : L.Hash) (p : (Bits L.KeyPosition₂ × L.Point) × Core L) =>
      if (L.encrypt H p.1.1 p.1.2).2 = p.2 then (1 : Bits Unit) ⧺ X.derive H p.1.1 (L.encrypt H p.1.1 p.1.2).1 p.2
      else 0 ⧺ X.derive H p.1.1 ζ p.2) (L.d / 2) (2 ^ 19 - 1) := by
  have given := IsProj.id (α := (Bits L.KeyPosition₂ × L.Point) × Core L)
  have again := (hashCircuit_encrypt Level.Listed.mem).comp_proj given.fst
  have derive := (hashCircuit_derive Level.Listed.mem X).comp_proj
    ((given.fst.fst.comp IsProj.id.fst).prodMk (IsProj.id.snd.prodMk IsProj.id.fst.snd))
  have whole := (hashCircuit_compare given.snd (.const ζ) again derive).select (IsProj.id.fst.sumElim IsProj.id.snd)
  refine (whole.mono ?_ ?_).congr fun H p => by dsimp only; split_ifs <;> rfl
  all_goals cost_at L

/-- The cost of answering a decapsulation query. -/
abbrev answerCost (L : Level) : Cost := { steps := L.d, hashes := 2 ^ 21, stored := 2 ^ 52 }

theorem routine_answer (few : J ≤ 2 ^ 20) (hH : Routine randomFunction H blockCost)
    (hΓ : Routine randomFunction Γ { hashes := 1 }) (hpk : IsProj pk) (ζ : Seed) {core : S → Fin J → Core L}
    (hcore : IsProj core) :
    Routine randomFunction (fun R s => answer X (fromTag (Γ R s)) ⟨pk s, ζ, core s⟩ (H R s)) (answerCost L) := by
  have opened := ((hashCircuit_check X ζ).routine hH).comp
    (((Routine.state hpk).prodMk (routine_fromTag hΓ)).prodMk .input)
  have whole := ((routine_among few (fun _ => True) hcore).ite (.state (.const 0)) opened).comp (routine_relabel X hpk)
  refine (whole.mono (by cost_at L)).congr fun R s ct => ?_
  simp only [answer, true_and]

/-- Given the point that a query is about, two look-ups decide whether the run stops and whether that stop counts. -/
theorem handles (few : J ≤ 2 ^ 20) (x : Fin J → L.Point) (measured : Bool) (chosen : Fin J → Prop) {ι κ : Type}
    [Finite ι] [Finite κ] {answer : randomFunction.Oracles → S → Bits ι → Bits κ}
    {about : randomFunction.Oracles → S → Bits ι → L.Point} {a b : Cost} (ha : Routine randomFunction answer a)
    (hb : Routine randomFunction about b) (c : Cost) (enough : a + (b + { steps := 2 ^ 11, stored := 2 ^ 31 }) ≤ c) :
    Handles answer (fun R s q => ∃ c, x c = about R s q)
      (fun R s superposed q => ∃ c, chosen c ∧ x c = about R s q ∧ (measured → superposed)) c := by
  refine ⟨_, _, enough, ha, fun superposed => ?_⟩
  have both := (routine_among (S := S) few (fun _ => True) (.const x)).prodMk
    (routine_among few (fun c => chosen c ∧ (measured → superposed)) (.const x))
  exact ((both.mono (d := { steps := 2 ^ 11, stored := 2 ^ 31 }) (by cost_at L)).comp hb).congr fun _ _ _ => by
    simp [and_assoc, and_comm]

end

/-! ## The program -/

/-- The blocks of the matrix, the public key, and the core ciphertexts of the challenges. -/
abbrev Material (L : Level) (J : ℕ) : Type := Blocks L × Bits L.KeyPosition₂ × (Fin J → Core L)

/-- The positions of the attacker's input. -/
abbrev InputPosition (L : Level) (J : ℕ) : Type := Input L.code L.KeyPosition₂ (Fin 320) L.CiphertextPosition₂ J

theorem len_material (few : J ≤ 2 ^ 20) : len (Material L J) ≤ 2 ^ 41 := by
  rw [Complexity.len_prod, Complexity.len_prod, Complexity.len_fun (ι := Fin J), Fintype.card_fin]
  exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _) _).trans (by cost_at L)

theorem card_inputPosition (few : J ≤ 2 ^ 20) : Fintype.card (InputPosition L J) ≤ 2 ^ 41 := by
  rw [Fintype.card_sum, Fintype.card_sum (β := Fin J × _), Fintype.card_prod, Fintype.card_fin J]
  exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _) _).trans (by cost_at L)

theorem len_state (few : J ≤ 2 ^ 20) : len (Material L J × Bits (InputPosition L J)) ≤ 2 ^ 42 := by
  rw [Complexity.len_prod, Complexity.len_fun (ι := InputPosition L J), Complexity.len_F2, Nat.mul_one]
  exact Nat.add_le_add (len_material few) (card_inputPosition few)

theorem hashCircuit_input (few : J ≤ 2 ^ 20) (ζ : Seed) (preKey : Fin J → Seed) :
    HashCircuit (fun (H : L.Hash) (w : Material L J) =>
      input X ⟨w.2.1, ζ, w.2.2⟩ (keys X ⟨w.2.1, ζ, w.2.2⟩ H preKey)) (2 ^ 54) (2 ^ 20) := by
  have pk := (IsProj.id (α := Material L J)).snd.fst
  have challenge (c : Fin J) :=
    have core := isProj_at (IsProj.id (α := Material L J)).snd.snd c
    (HashCircuit.circuit ((hasCirc_relabel Level.Listed.mem X).comp_proj (pk.prodMk core))).append
      ((hashCircuit_derive Level.Listed.mem X).comp_proj (pk.prodMk ((IsProj.const (preKey c)).prodMk core)))
  have challenges := (HashCircuit.pi challenge).select
    (IsProj.pi (f := uncurry) fun p => isProj_at (isProj_at IsProj.id p.1) p.2)
  have whole := (HashCircuit.wires pk).append ((HashCircuit.wires (.const ζ)).append challenges)
  refine (whole.mono ?_ ?_).congr fun _ _ => rfl
  all_goals rw [Fintype.card_fin]; omega

/-- What one run costs. The rest of `Trun` is for computing syndromes. -/
def runCost (L : Level) (u : Usage) : ℕ := u.steps + 2 ^ 21 * u.N + 2 ^ 42 * u.g + 3 * L.d * u.Nd + 2 ^ 55

omit [L.Listed] in
/-- This leaves room for each hash query, decapsulation query and query in superposition, and for the setup. -/
theorem le_runCost {u : Usage} {hash decaps superposed setup : ℕ} (priced : hashGates * u.Q ≤ u.g) (h₁ : hash ≤ 2 ^ 21)
    (h₂ : decaps ≤ 3 * L.d) (h₃ : superposed ≤ 2 ^ 47) (h₄ : setup ≤ 2 ^ 55) :
    u.steps + hash * u.N + decaps * u.Nd + 2 ^ 12 * (u.g + superposed * u.Q) + setup ≤ runCost L u := by
  have := Nat.mul_le_mul_right u.N h₁
  have := Nat.mul_le_mul_right u.Nd h₂
  have := Nat.mul_le_mul_right u.Q h₃
  unfold hashGates at priced
  unfold runCost
  omega

/-- The part of the experiment that needs the random function. -/
def Choices.runOn (ω : Choices L J) (measured : Bool) (w : Material L J) : Law (Set (Fin J)) :=
  (unif (Pads L)).bind fun Γ => (unif L.Hash).bind fun H =>
    oneRun X B ⟨w.2.1, ω.ζ, w.2.2⟩ Γ (retagged ω.seed Γ ((columnsAt ω.seed).write H w.1))
      (keys X ⟨w.2.1, ω.ζ, w.2.2⟩ H ω.preKey) ω.point measured

/-- **One run is a program.** It reports whether the run stops for one of the `chosen` challenges. -/
theorem isTest_runOn (few : J ≤ 2 ^ 20) (ω : Choices L J) (measured : Bool) (chosen : Fin J → Prop) :
    IsTest (B.gates = 0)
      (fun w => (ω.runOn X B measured w).map fun stopped => decide (∃ c, chosen c ∧ c ∈ stopped))
      (runCost L (usage B)) := by
  let shown (w : Material L J) : Shown L J := ⟨w.2.1, ω.ζ, w.2.2⟩
  let hash R (w : Material L J) := retagged ω.seed (padsOf R) ((columnsAt ω.seed).write (hashOf R) w.1)
  let O R w : (Queries L).Oracles := twoOracles (hash R w) (answer X (fromTag (padsOf R)) (shown w) (hash R w))
  let Y R w := punctures X (shown w) (padsOf R) ω.point
  let F R w q := ∃ c, chosen c ∧ Counts X (shown w) (padsOf R) ω.point measured c q
  refine ⟨fun R w => stopsAt B (O R w) (Y R w) (input X (shown w) (keys X (shown w) (hashOf R) ω.preKey)) (F R w),
    fun w => ?_, fun z => ?_⟩
  · simp only [Law.mass_map, decide_eq_true_eq, Choices.runOn, Law.pr_bind, pr_oneRun]
    rw [← ex_runFunction]
  -- The state of the program consists of what it is given and the attacker's input.
  obtain ⟨read, wired, reads⟩ : ∃ read : _ → Material L J, IsProj read ∧ ∀ w, read (Complexity.bits w) = w :=
    ⟨_, Complexity.isProj_ofBits id, (Complexity.bitsEquiv (Material L J)).symm_apply_apply⟩
  have material := (IsProj.id (α := Material L J × Bits (InputPosition L J))).fst
  have setup := (Routine.input.prodMk ((hashCircuit_input X few ω.ζ ω.preKey).routine
    (routine_marked (S := Unit) z 0))).comp (Routine.input.proj wired)
  have block := routine_hash ω.seed z material.fst
  have hashes := handles few ω.point measured chosen block (Routine.input.proj (isProj_comp IsProj.id pointPlace))
    { steps := 2 ^ 16, hashes := 4, stored := 2 ^ 33 } (by simp)
  have decapsulations := handles few ω.point measured chosen
    (routine_answer X few block (routine_pads z) material.snd.fst ω.ζ material.snd.snd)
    ((routine_fromTag (routine_pads z)).comp (routine_relabel X material.snd.fst))
    { steps := 9 * L.d / 8, hashes := 2 ^ 21 + 1, stored := 2 ^ 53 } (by cost_at L)
  obtain ⟨M, cost, noGates, accepts⟩ := exists_punctured B (by decide)
    (prepare := fun R y => (read y, input X (shown (read y))
      (keys X (shown (read y)) (hashOf (runFunction (R ()) z)) ω.preKey)))
    (fun R s => O (runFunction (R ()) z) s.1) (fun R s => Y (runFunction (R ()) z) s.1)
    (fun R s => F (runFunction (R ()) z) s.1) (setup.mono (d := { steps := 2 ^ 54, hashes := 2 ^ 20 }) (by simp)) rfl
    IsProj.id.snd hashes decapsulations
  refine ⟨M, cost.trans (le_runCost (usage_bounds B).1 (by decide) ?_ ?_ ?_), noGates,
    fun R w => by simp only [accepts, reads]⟩
  · cost_at L
  · exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 18 (len_state few)) _) _).trans (by decide)
  · exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (len_state few)) _)
      (card_inputPosition few)) _).trans (by cost_at L)

end EitherKEM.LWE
