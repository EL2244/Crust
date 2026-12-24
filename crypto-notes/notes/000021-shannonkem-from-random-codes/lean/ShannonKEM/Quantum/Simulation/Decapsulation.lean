import ShannonKEM.Quantum.Facts.Statements
import ShannonKEM.Quantum.Simulation.Preparation
import ShannonKEM.Quantum.Simulation.Oracles
import ShannonKEM.Quantum.Simulation.Tags
/-!
# Answering a decapsulation query

The solver takes the message out of the tag, encrypts it again and compares. The encryption accounts
for nearly all of the cost. The same circuits compute the attacker's input.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params
variable {Ω ι κ : Type} {L : QuantumLevel} {n u S a b h : ℕ} {R : Ω → RandomFunction}
  {K : Set (Item Ω)}

theorem evaluates_circuit (C : Circuit ι κ) : Evaluates R K (2 + C.cost) fun _ => C.eval := by
  have steps (l : List (Step noQueries (ι ⊕ C.Wire))) (gates : ∀ s ∈ l, ∃ op a b c, s = .gate op a b c) :
      ∀ K (s : Ω → State (ι ⊕ C.Wire)), Known R K 0 (fun ω => (s ω).wires) →
        Known R K (l.map Step.cost).sum fun ω => (l.foldl (Step.run fun _ => id) (s ω)).wires := by
    induction l with
    | nil => exact fun _ _ h => h
    | cons step l ih =>
      obtain ⟨op, a, b, c, rfl⟩ := gates step List.mem_cons_self
      refine fun K s h => Known.bind (n := 1) (Known.gate op (h.bit a) (h.bit b)) fun K' sub new =>
        ih (fun s hs => gates s (List.mem_cons_of_mem _ hs)) K' _
          (((h.more sub).append new).select le_rfl fun w => ?_)
      by_cases here : c = w
      · exact ⟨inr (), fun ω => here ▸ (write_at (s ω) (w := fun _ : Unit => c) (fun _ _ _ => rfl)
          (fun _ => op ((s ω).wires a) ((s ω).wires b)) ()).symm⟩
      · exact ⟨inl w, fun ω => (write_elsewhere (s ω) (fun _ : Unit => c) _ fun _ => here).symm⟩
  exact fun K' _ x hx => (Known.const (0 : Bits C.Wire)).bind fun K'' sub zero =>
    (steps C.steps C.gates_only K'' (fun ω => .start (x ω)) ((hx.more sub).append zero)).comp C.output

theorem evaluates_program {D E : Type} {H : Ω → Bits D → Bits E} (hash : Evaluates R K h H)
    (M : Program D E κ ι) (circuit : Transform.IsCircuit M) :
    Evaluates R K (M.cost h) fun ω x => M.run (H ω) x fun _ => [] := by
  induction M with
  | out σ => exact fun _ _ _ hx => hx.comp σ
  | gate op i j M ih =>
    intro K' sub x hx
    exact (((ih circuit).more sub).apply (u := fun ω o => o.elim (op (x ω i) (x ω j)) (x ω))
      ((hx.append (Known.gate op (hx.bit i) (hx.bit j))).select le_rfl fun
        | none => ⟨inr (), fun _ => rfl⟩
        | some i => ⟨inl i, fun _ => rfl⟩)).le (Nat.add_comm ..).le
  | hash σ M ih =>
    intro K' sub x hx
    exact (((ih circuit).more sub).apply ((hash sub (hx.comp σ)).append hx)).le (Nat.add_comm ..).le
  | load => exact circuit.elim
  | store => exact circuit.elim

/-- The sizes for which the costs are counted. The table is divided among `n` workers. -/
structure Fits (L : QuantumLevel) (n : ℕ) : Prop where
  sizes : L.params.m ≤ 264 ∧ L.params.k ≤ 2 ^ 18 ∧ L.params.ℓA ≤ 128 ∧ L.params.ℓB ≤ 128 ∧
    L.params.slots ≤ 2 ^ 15 ∧ L.params.keyLength ≤ 384 ∧ L.params.ℓB * L.params.t ≤ 2 ^ 16 ∧
    L.params.code.first.h + L.params.code.second.h ≤ 32
  costs : L.params.digestGates ≤ L.d ∧ 2 ^ 31 ≤ L.d ∧ L.d ≤ 2 ^ 33 ∧ n ≤ 2200
  table : (L.params.k + L.params.slots + 127) / 128 * ((L.params.k + L.params.ℓA + 1087) / 1088) ≤
    n * 128

theorem Fits.positions (fits : Fits L n) : Fintype.card L.params.CiphertextPosition ≤ 2 ^ 26 ∧
    Fintype.card L.params.KeyPosition ≤ 2 ^ 26 := by
  obtain ⟨-, k, ℓA, ℓB, -⟩ := fits.sizes
  have := Nat.mul_le_mul ℓB (Nat.add_le_add k ℓA)
  have := Nat.mul_le_mul ℓA k
  have : L.params.fill < 8 := Nat.mod_lt _ (by decide)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem Fits.challenge (fits : Fits L n) (few : S ≤ 2 ^ 20) :
    Fintype.card (L.params.Challenge S) ≤ 2 ^ 48 := by
  have := fits.positions
  have := fits.sizes
  have := Nat.mul_le_mul few
    (by omega : Fintype.card L.params.CiphertextPosition + L.params.keyLength ≤ 2 ^ 27)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at *
  omega

variable (X : L.params.Implementation) {H final : Ω → L.params.Hash} {pk : Ω → L.params.PublicKey}
  {ct : Ω → L.params.Ciphertext}

theorem known_of_circuit {gates queries : ℕ} {f} (circuit : L.params.HasHashCircuit (Out := κ) gates queries f)
    (hash : Evaluates R K h H) {x : Ω → L.params.Point} (hpk : Known R K 0 pk) (hx : Known R K a x) :
    Known R K (a + gates + queries * h) fun ω => f (H ω) (pk ω) (x ω) := by
  obtain ⟨M, isCircuit, cost, spec⟩ := circuit h
  exact ((evaluates_program hash M isCircuit).apply (hpk.append hx)).congr (by omega)
    fun _ => congrFun (spec ..)

theorem known_relabel (fits : Fits L n) (hpk : Known R K 0 pk) (hct : Known R K 0 ct) :
    Known R K (2 * L.d) fun ω => X.relabel (pk ω) (ct ω) := by
  have pad : Known R K (2 + X.pkh.cost + 2 + 2) fun ω => (0 ⧺ (fun i =>
      if i.1 < 1344 then 0 else bitAt (X.pkh.eval (pk ω)) (i.1 - 1344)) ⧺ 0 : L.params.Ciphertext) := by
    refine ((evaluates_circuit X.pkh (fun _ h => h) hpk).bitAt.append
      (.const fun _ : Unit => 0)).select le_rfl ?_
    rintro (_ | i | _)
    · exact ⟨inr (), fun _ => rfl⟩
    · by_cases early : i.1 < 1344
      · exact ⟨inr (), fun _ => by simp only [Sum.elim_inl, Sum.elim_inr, ite_eq_left early]⟩
      · exact ⟨inl (i.1 - 1344), fun _ => by simp only [Sum.elim_inl, Sum.elim_inr, ite_eq_right early]⟩
    · exact ⟨inr (), fun _ => rfl⟩
  exact (hct.add pad).le (by have := fits.positions; have := fits.costs; have := X.small; omega)

theorem known_derive (fits : Fits L n) (hash : Evaluates R K (2 ^ 23) final) {key : Ω → Seed}
    (hpk : Known R K 0 pk) (hkey : Known R K 0 key) (hct : Known R K a ct) :
    Known R K (a + 4 * L.d) fun ω => X.derive (final ω) (pk ω) (key ω) (ct ω) := hct.bind fun K' sub hct => by
  have digest := ((evaluates_circuit X.digest).apply
    (((evaluates_circuit X.pkh).apply (hpk.more sub)).append hct)).bitAt
  have number (d : Ω → ℕ → Bit) {c : ℕ} (known : Known R K' c d) : Known R K' (c + 2) fun ω (i : Fin 64) =>
      if (20 + 256 * toNumber (fun i => d ω (L.params.m + 256 + i)) 56).testBit i then 1 else 0 := by
    refine (known.append (.const id)).select le_rfl fun i => ?_
    have bits (v : ℕ) : (20 + 256 * v).testBit i = if i.1 < 8 then Nat.testBit 20 i else v.testBit (i - 8) :=
      by rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add v (by decide : 20 < 2 ^ 8) i
    simp only [bits]
    by_cases early : i.1 < 8
    · exact ⟨inr (if Nat.testBit 20 i then 1 else 0), fun _ => by simp only [ite_eq_left early]; rfl⟩
    · exact ⟨inl (L.params.m + 256 + (i - 8)), fun _ => by
        simp only [ite_eq_right early]
        rw [ite_testBit_toNumber _ (by omega)]
        rfl⟩
  have input := (((number _ digest).append (hkey.more sub)).append
    (digest.comp fun i : Fin 256 => L.params.m + i)).append
    ((hct.comp inl).append (digest.comp fun i : Fin L.params.m => 0 + i))
  exact (((hash.more sub).apply input).bitAt.comp fun i : Fin L.params.keyLength => 0 + i).le
    (by have := fits.costs; have := X.small; omega)

/-- The solver has stored what the attacker's oracles need to know about the stage. -/
structure Stores (K : Set (Item Ω)) (st : Ω → L.params.Stage S) : Prop where
  constants : HasConstants K
  pk : bitsOf (fun ω => (st ω).pk) ⊆ K
  ζ : bitsOf (fun ω => (st ω).ζ) ⊆ K
  challenge : ∀ s, bitsOf (fun ω => (st ω).challenge s) ⊆ K
  preKey : ∀ s, bitsOf (fun ω => (st ω).preKey s) ⊆ K
  challenges : listTable (fun s ω => (st ω).challenge s) ∈ K
  preKeys : listTable (fun s ω => (st ω).preKey s) ∈ K

theorem Stores.more {K' : Set (Item Ω)} {st : Ω → L.params.Stage S} (h : Stores K st) (sub : K ⊆ K') :
    Stores K' st :=
  ⟨fun b => sub (h.constants b), fun _ hg => sub (h.pk hg), fun _ hg => sub (h.ζ hg),
    fun s _ hg => sub (h.challenge s hg), fun s _ hg => sub (h.preKey s hg),
    sub h.challenges, sub h.preKeys⟩

/-- The places of three single bits. -/
private def three : Fin 3 → Unit ⊕ Unit ⊕ Unit := ![inl (), inr (inl ()), inr (inr ())]

/-- On this stage a ciphertext is valid if it is the encryption of a point that is read from it. -/
def Decapsulates (R : Ω → RandomFunction) (K : Set (Item Ω)) (st : Ω → L.params.Stage S) : Prop :=
  ∃ (H : Ω → L.params.Hash) (x : Ω → L.params.Ciphertext → L.params.Point),
    Evaluates R K 550000 H ∧ Evaluates R K (2 ^ 23) x ∧ ∀ ω ct, (st ω).recover ct =
      if encrypt (H ω) (st ω).pk (x ω ct) = ct then some (preKey (H ω) (st ω).pk (x ω ct)) else none

theorem evaluates_point {P : Params} (split : Fin u ⊕ Fin P.m ≃ Fin 1088) {G : Ω → Pads P u}
    (pads : Evaluates R K (2 ^ 20) G) :
    Evaluates R K (2 ^ 23) fun ω (ct : P.Ciphertext) => saltOf ct ⧺ messageOf split (G ω) ct := by
  have total : u + P.m = 1088 := by simpa using Fintype.card_congr split
  intro K' sub ct hct
  have second := hct.comp fun o : Fin 1088 => inr (inl ⟨768 + o, by omega⟩)
  have pad := (pads.more sub).apply ((hct.comp inl).append (second.comp fun i => split (inl i)))
  exact ((hct.comp inl).append ((second.comp fun j => split (inr j)).add pad)).le (by count_positions)

variable {st : Ω → L.params.Stage S}

/-- The validity bit, and the pre-key or ζ. -/
theorem known_accepted (fits : Fits L n) (facts : L.Facts) (stores : Stores K st)
    (can : Decapsulates R K st) (hct : Known R K 0 ct) : Known R K (588 * L.d) fun ω =>
      (fun _ : Unit => truth ((st ω).accepted X (ct ω)).isSome) ⧺
        ((st ω).accepted X (ct ω)).getD (st ω).ζ := by
  obtain ⟨H, x, hash, point, recover⟩ := can
  have core := known_relabel X fits (.given stores.pk) hct
  have again := known_of_circuit facts.encrypt_circuit hash (.given stores.pk) (point.apply core)
  have key := known_of_circuit facts.preKey_circuit hash (.given stores.pk) (point.apply core)
  have barred := (evaluates_table stores.challenges).apply core
  have valid := Known.gate (fun a b => truth (a = 1 ∧ ¬ b = 1)) (again.equals core) barred
  refine (Known.bind valid fun _ sub valid =>
    valid.append (Known.ite valid (key.more sub) ((Known.given stores.ζ).more sub))).congr ?_ fun ω i => ?_
  · have := fits.positions
    have := fits.costs
    rw [Fintype.card_fin, Fintype.card_unit]
    omega
  simp only [Stage.accepted, recover, eq_comm (a := (st ω).challenge _)]
  generalize X.relabel (st ω).pk (ct ω) = c
  generalize encrypt (H ω) (st ω).pk (x ω c) = c', preKey (H ω) (st ω).pk (x ω c) = k
  by_cases challenge : ∃ s, c = (st ω).challenge s <;> by_cases valid : c' = c <;>
    simp only [truth_eq_one, challenge, valid] <;> simp

/-- **The decapsulation oracle with its flags.** -/
theorem evaluates_decaps (fits : Fits L n) (facts : L.Facts) (stores : Stores K st)
    (can : Decapsulates R K st) (last : Evaluates R K (2 ^ 23) final) (focus : Focus S) :
    Evaluates (ι := L.params.CiphertextPosition) (κ := (Unit ⊕ Fin L.params.keyLength) ⊕ Fin 3) R K
      (598 * L.d) fun ω => withFlags ((st ω).oracles X (final ω)) ((st ω).flags X focus) .decaps := by
  intro K₁ sub₁ ct hct
  obtain ⟨H, x, hash, point, recover⟩ := can
  rw [show 598 * L.d = 588 * L.d + 10 * L.d by omega]
  refine (known_accepted X fits facts (stores.more sub₁)
    ⟨H, x, hash.more sub₁, point.more sub₁, recover⟩ hct).bind fun K₂ sub accepted => ?_
  have stores := (stores.more sub₁).more sub
  have hct := hct.more sub
  have key : Known R K₂ 0 fun ω => ((st ω).accepted X (ct ω)).getD (st ω).ζ := accepted.comp inr
  have shared := known_derive X fits ((last.more sub₁).more sub) (.given stores.pk) key
    (known_relabel X fits (.given stores.pk) hct)
  have any := (evaluates_table stores.preKeys).apply key
  have no := Known.const (R := R) (K := K₂) fun _ : Unit => truth False
  have flags : Known R K₂ (2 ^ 20) fun ω i => truth ((st ω).flags X focus i .decaps (ct ω)) := by
    cases focus with
    | nothing => exact (no.comp fun _ => ()).le (by omega)
    | all =>
      exact ((Known.append any (no.append no)).comp three).congr (by count_positions)
        fun _ i => by fin_cases i <;> rfl
    | one s =>
      have own := key.equals (.given (stores.preKey s))
      have others := Known.gate (fun a b => truth (a = 1 ∧ ¬ b = 1)) any own
      simp only [truth_eq_one] at others
      have salt := (hct.comp inl).equals ((Known.given (stores.challenge s)).comp inl)
      exact ((Known.append own (Known.append others salt)).comp three).congr (by count_positions)
        fun _ i => by fin_cases i <;> rfl
  refine (((accepted.comp inl).append shared).append flags).congr (by have := fits.costs; omega) ?_
  rintro ω ((v | _) | _)
  · show truth _ = (if ((st ω).accepted X (ct ω)).isSome then 1 else 0 : Bits Unit) v
    split_ifs with h
    exacts [truth_pos h, truth_neg h]
  all_goals rfl

/-- The attacker's input, with real or uniform keys. -/
def inputOf (real : Bool) (st : L.params.Stage S) (final : L.params.Hash)
    (random : Fin S → Bits (Fin L.params.keyLength)) : Bits (L.params.Challenge S) :=
  st.input X fun s => if real then X.derive final st.pk (st.preKey s) (st.challenge s) else random s

theorem known_input (fits : Fits L n) (few : S ≤ 2 ^ 20) (real : Bool) {st : Ω → L.params.Stage S}
    (stores : Stores K st) {final : Ω → L.params.Hash} (last : Evaluates R K (2 ^ 23) final)
    {random : Ω → Fin S → Bits (Fin L.params.keyLength)} (keys : ∀ s, Known R K (2 ^ 39) (random · s)) :
    Known R K (2 ^ 61) fun ω => inputOf X real (st ω) (final ω) (random ω) := by
  have costs := fits.costs
  have key (s) : Known R K (2 ^ 39) fun ω =>
      if real then X.derive (final ω) (st ω).pk ((st ω).preKey s) ((st ω).challenge s) else random ω s := by
    cases real
    · exact keys s
    · exact (known_derive X fits last (.given stores.pk) (.given (stores.preKey s))
        (.given (stores.challenge s))).le (by omega)
  have all : S * (2 * L.d + 2 ^ 39) ≤ 2 ^ 20 * 2 ^ 40 := Nat.mul_le_mul few (by omega)
  exact ((Known.given stores.pk).append ((Known.given stores.ζ).append (Known.family fun s =>
    (known_relabel X fits (.given stores.pk) (.given (stores.challenge s))).append (key s)))).le
    (by count_positions)

end ShannonKEM.KEM.Simulation
