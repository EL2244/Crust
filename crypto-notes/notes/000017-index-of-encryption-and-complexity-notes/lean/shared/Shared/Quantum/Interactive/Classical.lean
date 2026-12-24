import Shared.Quantum.Interactive.Runs
import Shared.Quantum.Circuits.Reversible
import Shared.Cryptography.Spaces

/-! # Quantum attackers can mount every classical chosen-ciphertext attack

The quantum attacker stays in a basis state, and gives each wire of the classical circuit a qubit of its own. So `PostQuantumCCA`
implies `Encryption.CCA`, with a constant loss in size. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Cryptography

namespace Interactive
variable {G : Set QGate} {Θ X : Type} [Bits X] {n c m s t : ℕ} {O : Θ → Str c → Option F2} {f g h : Θ → Fin n → Bool}
  {W : Set (Θ → F2)}

/-! ## Steps between basis states

The parameter `θ` stands for everything on which a run depends: the oracles and the inputs. -/

/-- One list of at most `s` steps, with the oracle `O θ`, takes the basis state `f θ` to `g θ`. -/
def Takes (G : Set QGate) (O : Θ → Str c → Option F2) (f g : Θ → Fin n → Bool) (s : ℕ) : Prop :=
  ∃ steps : List (OracleStep G c (Option F2) n), steps.length ≤ s ∧
    ∀ θ rest, rest 0 = 0 → runSteps (O θ) steps (ket (f θ)) rest = rest (ket (g θ))

theorem Takes.mono (takes : Takes G O f g s) (le : s ≤ t) : Takes G O f g t :=
  let ⟨steps, size, run⟩ := takes
  ⟨steps, size.trans le, run⟩

protected theorem Takes.trans : Takes G O f g s → Takes G O g h t → Takes G O f h (s + t)
  | ⟨steps, size, run⟩, ⟨steps', size', run'⟩ => ⟨steps ++ steps', by rw [List.length_append]; omega, fun θ rest zero => by
    rw [runSteps_append, run θ _ (runSteps_zero _ _ zero), run' θ rest zero]⟩

theorem Takes.of_reversible (hG : toffoliHadamard ⊆ G) : ReversiblyTakes f g s → Takes G O f g s
  | ⟨C, size, run⟩ => by
    have sub : reversibleGates ⊆ G := reversibleGates_subset.trans hG
    refine ⟨(C.ofSubset sub).map .gate, by simpa using size, fun θ rest _ => ?_⟩
    rw [runSteps_gates, QCircuit.op_ofSubset, run]

/-- The string `f θ`, with `x θ` added in the positions `w`. -/
def added (f : Θ → Fin n → Bool) (w : Idx X ↪ Fin n) (x : Θ → X) (θ : Θ) (i : Fin n) : Bool := xor (f θ i) (placeBits w (x θ) i)

theorem writeBits_ket (f : Θ → Fin n → Bool) (w : Idx X ↪ Fin n) (x : Θ → X) (θ : Θ) :
    writeBits w (x θ) *ᵥ ket (f θ) = ket (added f w x θ) := by
  rw [writeBits_eq, basisMap_mulVec_ket]
  rfl

theorem Takes.query {y : Θ → Str c} {question : Fin c → Fin n} (reads : ∀ θ j, f θ (question j) = decide (y θ j = 1))
    (answer : Idx (Option F2) ↪ Fin n) : Takes G O f (added f answer fun θ => O θ (y θ)) 1 := by
  refine ⟨[.query question answer], le_rfl, fun θ rest zero => ?_⟩
  rw [runSteps, measureBits_of_certain (x := y θ) (fun z hz => ?_) fun _ => by simpa [runSteps] using zero]
  · exact congrArg rest (writeBits_ket f answer (fun θ => O θ (y θ)) θ)
  · obtain rfl : z = f θ := by_contra fun ne => hz (ket_of_ne ne)
    exact readBits_eq_iff.2 (reads θ)

/-! ## A qubit for each wire -/

/-- The first `m` qubits hold all the wires `W`, and the others are blank. -/
structure Holds (f : Θ → Fin n → Bool) (m : ℕ) (W : Set (Θ → F2)) : Prop where
  blank : ∀ θ (i : Fin n), m ≤ i.val → f θ i = false
  wire : ∀ u ∈ W, ∃ i : Fin n, i.val < m ∧ ∀ θ, f θ i = decide (u θ = 1)

theorem Holds.mono (holds : Holds f m W) {m' : ℕ} {W' : Set (Θ → F2)} (le : m ≤ m') (sub : W' ⊆ W) : Holds f m' W' :=
  ⟨fun θ i hi => holds.blank θ i (le.trans hi), fun u hu => (holds.wire u (sub hu)).imp fun _ hi => ⟨hi.1.trans_le le, hi.2⟩⟩

/-- A string is written to the next blank qubits. -/
theorem Holds.write (holds : Holds f m W) (room : m + len X ≤ n) (x : Θ → X) :
    ∃ w : Idx X ↪ Fin n, (∀ j, m ≤ (w j).val ∧ (w j).val < m + len X) ∧
      Holds (added f w x) (m + len X) (W ∪ Set.range fun j θ => bit j (x θ)) := by
  have number : Idx X ≃ Fin (len X) := Fintype.equivFinOfCardEq card_idx
  obtain ⟨w, block⟩ : ∃ w : Idx X ↪ Fin n, ∀ j, m ≤ (w j).val ∧ (w j).val < m + len X :=
    ⟨⟨fun j => ⟨m + number j, (Nat.add_lt_add_left (number j).2 m).trans_le room⟩,
      fun _ _ e => number.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))⟩,
      fun j => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (number j).2 m⟩⟩
  have outside (θ : Θ) {i : Fin n} (hi : i.val < m ∨ m + len X ≤ i.val) : added f w x θ i = f θ i := by
    rw [added, placeBits_of_notMem, Bool.xor_false]
    rintro ⟨j, rfl⟩
    have := block j
    omega
  refine ⟨w, block, fun θ i hi => (outside θ (.inr hi)).trans (holds.blank θ i (by omega)), ?_⟩
  rintro u (hu | ⟨j, rfl⟩)
  · obtain ⟨i, hi, value⟩ := holds.wire u hu
    exact ⟨i, by omega, fun θ => (outside θ (.inl hi)).trans (value θ)⟩
  · exact ⟨w j, (block j).2, fun θ => by rw [added, holds.blank θ _ (block j).1, placeBits_apply, Bool.false_xor, toBools]⟩

/-- A gate on wires or constants is computed into the next blank qubit. -/
theorem Holds.gate (holds : Holds f m W) (room : m < n) (op : F2 → F2 → F2) {a b : Θ → F2}
    (ha : a ∈ W ∨ a = 0) (hb : b ∈ W ∨ b = 0) :
    ∃ g, ReversiblyTakes f g 4 ∧ Holds g (m + 1) (insert (fun θ => op (a θ) (b θ)) W) := by
  have earlier {i : Fin n} (hi : i.val ≠ m) : i ≠ ⟨m, room⟩ := fun e => hi (congrArg Fin.val e)
  have readable {u : Θ → F2} (hu : u ∈ W ∨ u = 0) : Readable f ⟨m, room⟩ fun θ => decide (u θ = 1) := by
    rcases hu with hu | rfl
    · obtain ⟨i, hi, value⟩ := holds.wire u hu
      exact .inr ⟨i, earlier hi.ne, fun θ => (value θ).symm⟩
    · exact .inl ⟨decide ((0 : F2) = 1), fun _ => rfl⟩
  have same : ∀ v : F2, (if decide (v = 1) then 1 else 0) = v := by decide
  refine ⟨_, .compute (fun p q => decide (op (if p then 1 else 0) (if q then 1 else 0) = 1)) (readable ha) (readable hb)
    fun θ => holds.blank θ _ le_rfl, fun θ i hi => ?_, ?_⟩
  · exact (Function.update_of_ne (earlier (by omega)) _ _).trans (holds.blank θ i (by omega))
  · rintro u (rfl | hu)
    · exact ⟨⟨m, room⟩, m.lt_succ_self, fun θ => by simp only [Function.update_self, same]⟩
    · obtain ⟨i, hi, value⟩ := holds.wire u hu
      exact ⟨i, by omega, fun θ => (Function.update_of_ne (earlier hi.ne) _ _).trans (value θ)⟩

/-- A whole circuit with an oracle is run on the input `x θ`. -/
theorem Holds.circuit (hG : toffoliHadamard ⊆ G) (O : Θ → Str c → Option F2) {x : Θ → X} (holds : Holds f m W)
    (input : ∀ j, (fun θ => bit j (x θ)) ∈ W) {U : Set ((Str c → Option F2) → X → F2)} (wires : OracleWires s U)
    (room : m + 2 + 2 * s ≤ n) :
    ∃ g, Takes G O f g (8 + 4 * s) ∧ Holds g (m + 2 + 2 * s) ((fun u θ => u (O θ) (x θ)) '' U) := by
  induction wires with
  | start =>
    obtain ⟨f₀, takes₀, holds₀⟩ := holds.gate (by omega) (fun _ _ => 0) (.inr rfl) (.inr rfl)
    obtain ⟨f₁, takes₁, holds₁⟩ := holds₀.gate (by omega) (fun _ _ => 1) (.inr rfl) (.inr rfl)
    refine ⟨f₁, .of_reversible hG (takes₀.trans takes₁), holds₁.mono (by omega) ?_⟩
    rintro _ ⟨_, ⟨_, ⟨j, rfl⟩ | ⟨v, rfl⟩, rfl⟩, rfl⟩
    · exact .inr (.inr (input j))
    · rcases F2.eq_zero_or_one v with rfl | rfl
      exacts [.inr (.inl rfl), .inl rfl]
  | @gate s U a b op _ ha hb ih =>
    obtain ⟨g, takes, holds'⟩ := ih (by omega)
    obtain ⟨g', takes', holds''⟩ := holds'.gate (by omega) op (.inl ⟨a, ha, rfl⟩) (.inl ⟨b, hb, rfl⟩)
    refine ⟨g', (takes.trans (.of_reversible hG takes')).mono (by omega), holds''.mono (by omega) ?_⟩
    rintro _ ⟨u, rfl | hu, rfl⟩
    exacts [.inl rfl, .inr ⟨u, hu, rfl⟩]
  | @query s U y j _ hy ih =>
    obtain ⟨g, takes, holds'⟩ := ih (by omega)
    have two : len (Option F2) = 2 := by simp
    choose question _ reads using fun i : Fin c => holds'.wire _ ⟨_, hy ⟨i, ()⟩, rfl⟩
    obtain ⟨answer, -, holds''⟩ := holds'.write (by omega) fun θ => O θ (y (O θ) (x θ))
    refine ⟨_, (takes.trans (.query (y := fun θ => y (O θ) (x θ)) (fun θ i => reads i θ) answer)).mono (by omega),
      holds''.mono (by omega) ?_⟩
    rintro _ ⟨u, rfl | hu, rfl⟩
    exacts [.inr ⟨j, rfl⟩, .inl ⟨u, hu, rfl⟩]

end Interactive

/-! ## The two stages -/

open Interactive
variable {G : Set QGate} {advice : Advice} {p c S : ℕ} {SK : Type}

theorem exists_quantum_attacker (hG : toffoliHadamard ⊆ G) {σ : ℕ}
    {choose : (Str c → Option F2) → Str p → (F2 → F2) × Str σ} {guess : (Str c → Option F2) → Str σ × Str c → F2}
    (hchoose : HasOracleCirc choose S) (hguess : HasOracleCirc guess S) :
    ∃ A : CCAAttacker G p c, A.size ≤ 12 * S + 20 ∧ A.start = zeros ∧ ∀ b pk enc dec, A.play b pk enc dec =
      (enc ((choose dec pk).1 b)).pr fun y => guess (rejecting y dec) ((choose dec pk).2, y) = 1 := by
  obtain ⟨s₁, small₁, U₁, wires₁, outputs₁⟩ := hchoose
  obtain ⟨s₂, small₂, U₂, wires₂, outputs₂⟩ := hguess
  have length (k : ℕ) : len (Str k) = k := by simp
  have := length p
  have := length c
  obtain ⟨n, hn⟩ : ∃ n, n = p + c + 4 * S + 4 := ⟨_, rfl⟩
  -- The first stage depends on the oracle and the public key.
  have empty : Holds (fun (_ : (Str c → Option F2) × Str p) (_ : Fin n) => false) 0 ∅ := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  obtain ⟨key, keyBlock, withKey⟩ := empty.write (X := Str p) (by omega) Prod.snd
  obtain ⟨f₁, ⟨steps₁, size₁, run₁⟩, holds₁⟩ := withKey.circuit hG Prod.fst (x := Prod.snd) (fun j => .inr ⟨j, rfl⟩) wires₁ (by omega)
  choose messages _ reads using fun b : F2 => holds₁.wire _ ⟨_, outputs₁ (.inl ⟨b, ()⟩), rfl⟩
  -- The second depends also on the challenge, and finds the state where the first has left it.
  have state : Holds (fun θ : ((Str c → Option F2) × Str p) × Str c => f₁ θ.1) (0 + len (Str p) + 2 + 2 * s₁)
      (Set.range fun j θ => bit j (choose θ.1.1 θ.1.2).2) := by
    refine ⟨fun θ => holds₁.blank θ.1, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi, value⟩ := holds₁.wire _ ⟨_, outputs₁ (.inr j), rfl⟩
    exact ⟨i, hi, fun θ => value θ.1⟩
  obtain ⟨challenge, challengeBlock, withChallenge⟩ := state.write (X := Str c) (by omega) Prod.snd
  obtain ⟨f₂, ⟨steps₂, size₂, run₂⟩, holds₂⟩ := withChallenge.circuit hG (fun θ => rejecting θ.2 θ.1.1)
    (x := fun θ => ((choose θ.1.1 θ.1.2).2, θ.2)) (by rintro (j | j); exacts [.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩]) wires₂ (by omega)
  obtain ⟨output, -, result⟩ := holds₂.wire _ ⟨_, outputs₂ (), rfl⟩
  have disjoint (i j) : key i ≠ challenge j := fun e => by
    have := keyBlock i
    have := challengeBlock j
    have := congrArg Fin.val e
    omega
  have blank (z : Fin n → Bool) (hz : zeros z ≠ 0) : (∀ i, z (key i) = false) ∧ ∀ j, z (challenge j) = false := by
    obtain rfl : z = fun _ => false := by_contra fun ne => hz (ket_of_ne ne)
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨⟨n, zeros, key, steps₁, messages, challenge, steps₂, output, disjoint, blank⟩,
    by simp only [CCAAttacker.size]; omega, rfl, fun b pk enc dec => ?_⟩
  let second (y : Str c) (ψ : Ket (Fin n → Bool)) : ℝ :=
    runSteps (rejecting y dec) steps₂ (writeBits challenge y *ᵥ ψ) fun φ => outcomeProb φ fun z => z output = true
  have zero : outcomeProb (0 : Ket (Fin n → Bool)) (fun z => z output = true) = 0 := by simp [outcomeProb]
  have second_zero (y : Str c) : second y 0 = 0 := by
    simp only [second, mulVec_zero]
    exact runSteps_zero _ _ zero
  have second_value (y : Str c) :
      second y (ket (f₁ (dec, pk))) = if guess (rejecting y dec) ((choose dec pk).2, y) = 1 then 1 else 0 := by
    have write := writeBits_ket (fun θ : _ × Str c => f₁ θ.1) challenge Prod.snd ((dec, pk), y)
    refine (congrArg (runSteps _ steps₂ · _) write).trans ((run₂ ((dec, pk), y) _ zero).trans ?_)
    rw [outcomeProb_ket]
    exact if_congr (by rw [result]; exact decide_eq_true_iff) rfl rfl
  have certain (z) (hz : ket (f₁ (dec, pk)) z ≠ 0) : readBits messages z = (choose dec pk).1 := by
    obtain rfl : z = f₁ (dec, pk) := by_contra fun ne => hz (ket_of_ne ne)
    exact readBits_eq_iff.2 fun b => reads b (dec, pk)
  calc runSteps dec steps₁ (writeBits key pk *ᵥ zeros) (fun ψ => measureBits messages ψ fun m φ => (enc (m b)).ex (second · φ))
      = measureBits messages (ket (f₁ (dec, pk))) fun m φ => (enc (m b)).ex (second · φ) :=
        (congrArg (runSteps dec steps₁ · _) (writeBits_ket (fun _ _ => false) key Prod.snd (dec, pk))).trans
          (run₁ (dec, pk) _ (by simp [measureBits, second_zero]))
    _ = (enc ((choose dec pk).1 b)).ex (second · (ket (f₁ (dec, pk)))) :=
        measureBits_of_certain certain fun _ => by simp [second_zero]
    _ = _ := by simp only [second_value, Law.pr_eq]

/-- **Security against quantum attackers includes security against classical ones.** -/
theorem PostQuantumCCA.cca {E : Encryption (Str p) SK F2 (Str c)} {T : ℕ} {ε : ℝ} (secure : PostQuantumCCA G advice E T ε)
    (hG : toffoliHadamard ⊆ G) (le : 12 * S + 20 ≤ T) : E.CCA S ε := by
  intro σ choose guess hchoose hguess
  obtain ⟨A, size, start, plays⟩ := exists_quantum_attacker hG hchoose hguess
  have allowed : advice.Allows A.start := by
    cases advice
    exacts [start, (start ▸ isState_zeros : IsState A.start)]
  have same (b : F2) : (E.ccaGame choose guess b).pr (· = 1) = A.accepts E b := by
    simp only [CCAAttacker.accepts, plays]
    refine Law.ex_congr E.gen fun k => Law.pr_congr (E.enc k.1 _) fun y => ?_
    refine iff_of_eq (congrArg (fun O => guess O _ = 1) (funext fun y' => ?_))
    by_cases h : y' = y <;> simp [rejecting, h]
  rw [same, same]
  exact secure A (size.trans le) allowed

theorem PostQuantumCCAEncryptionExists.ccaEncryptionExists (h : PostQuantumCCAEncryptionExists G advice Polynomially)
    (hG : toffoliHadamard ⊆ G) : CCAEncryptionExists Polynomially := by
  obtain ⟨p, s, c, E, efficient, secure⟩ := h
  refine ⟨p, s, c, E, efficient, fun j => ?_⟩
  filter_upwards [secure (j + 1), Filter.eventually_ge_atTop 32] with n secure large
  have pos : 0 < n ^ j := Nat.pow_pos (by omega)
  have room : 32 * n ^ j ≤ n ^ (j + 1) := pow_succ' n j ▸ Nat.mul_le_mul_right _ large
  have loss : (1 / (n ^ (j + 1) : ℕ) : ℝ) ≤ 1 / (n ^ j : ℕ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 (by omega))
  exact ⟨le_trans secure.1 loss, fun σ choose guess hchoose hguess =>
    (secure.2.cca (S := n ^ j) hG (by omega) σ choose guess hchoose hguess).trans loss⟩

end Shared.Quantum
