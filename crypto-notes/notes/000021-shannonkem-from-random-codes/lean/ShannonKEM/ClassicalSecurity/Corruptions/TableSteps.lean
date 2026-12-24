import ShannonKEM.Background.Circuits.HashCalls
import ShannonKEM.ClassicalSecurity.Corruptions.QueryTrees
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.TablesInMemory
/-!
# A simulator that hashes through a table of fixed values

In the game with corruptions, all keys but one are built into a simulator, together with the hash
values from which they grow. So the simulator looks up every hash input in a table of fixed values before
it asks its own hash function. This file counts the steps of hashing, encrypting and following a chain in
this way. Each query costs at most 2^13 more than before, even if it is also watched and logged
(`handle_hash_query`).

The memory `[1]` holds the log of hash queries, `[2]` the fixed values, and `[3]` the watched queries.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Simulator
open Classical Sum Cca
set_option maxRecDepth 20000
variable {X K C J I A O : Type} {lm h d c n : ℕ} {μ : (X → ℚ) → ℚ} {H : X → Hash lm}
  {D : X → K → (C → Bit) → Option (Fin 320) → Bit} {W : Wires X} {m : X → Memory} {v : X → ℚ}

/-! ## Computing strings -/

/-- For `n` more steps, a program can add the bits of `value` to its wires `W`. The memory `m` stays as
it is. -/
def CanCompute (μ : (X → ℚ) → ℚ) (H : X → Hash lm) (D : X → K → (C → Bit) → Option (Fin 320) → Bit)
    (h d n : ℕ) (W : Wires X) (m : X → Memory) (value : X → I → Bit) : Prop :=
  ∀ c v, (∀ V, Later W V → HasV V value → Attains μ H D h d c V m v) → Attains μ H D h d (c + n) W m v

namespace CanCompute
variable {a : X → I → Bit} {b : X → J → Bit} {n' : ℕ}

theorem mono (can : CanCompute μ H D h d n W m a) (le : n ≤ n') : CanCompute μ H D h d n' W m a :=
  fun c v next => (can c v next).mono (Nat.add_le_add_left le c)

theorem of_hasV (has : HasV W a) : CanCompute μ H D h d n W m a :=
  fun _ _ next => (next W id has).mono (Nat.le_add_right ..)

theorem of_gates (gates : Cost n W (vec a)) : CanCompute μ H D h d n W m a :=
  fun _ _ next => Attains.gates gates fun V later made => next V later (hasV made)

/-- Compute `a`, and then `b` from it. -/
theorem bind (first : CanCompute μ H D h d n W m a)
    (second : ∀ V, Later W V → HasV V a → CanCompute μ H D h d n' V m b) :
    CanCompute μ H D h d (n' + n) W m b := fun c v next =>
  Nat.add_assoc c n' n ▸ first (c + n') v fun V later has =>
    second V later has c v fun V' later' => next V' fun g => later' (later g)

/-- Compute one string for each index. -/
theorem all [Fintype I] {value : X → I → O → Bit}
    (each : ∀ i V, Later W V → CanCompute μ H D h d n V m fun x => value x i) :
    CanCompute μ H D h d (Nat.card I * n) W m fun x (p : I × O) => value x p.1 p.2 := by
  have some (l : List I) (c v)
      (next : ∀ V, Later W V → (∀ i ∈ l, HasV V fun x => value x i) → Attains μ H D h d c V m v) :
      Attains μ H D h d (c + l.length * n) W m v := by
    induction l generalizing c with
    | nil => exact (next W id nofun).mono (Nat.le_add_right ..)
    | cons i l ih =>
      refine (ih (c + n) fun V later rest => each i V later c v fun V' later' first => ?_).mono
        (by rw [List.length_cons, Nat.succ_mul]; omega)
      exact next V' (fun g => later' (later g))
        (List.forall_mem_cons.2 ⟨first, fun j member => hasV_later (rest j member) later'⟩)
  rw [← length_elements]
  exact fun c v next => some (elements I) c v fun V later has =>
    next V later fun p => has p.1 (enum_spec.2 _) p.2

end CanCompute

/-! ## Writing tables into the memories `[r]`, `[r + 1]`, ... -/

/-- These memories are empty. -/
def EmptyFrom (r : ℕ) (m : X → Memory) : Prop := ∀ x i u, r ≤ i → m x ([i], u) = []

/-- Only these memories differ between `m` and `m'`. -/
def OnlyChangesFrom (r : ℕ) (m m' : X → Memory) : Prop :=
  ∀ x p, (∀ i, r ≤ i → p.1 ≠ [i]) → m' x p = m x p

/-- Write a table that is zero outside some points into the first empty memory. It stays there while
further tables are written. -/
theorem append_table [Fintype A] [Fintype O] [Fintype I] {r : ℕ} (empty : EmptyFrom r m)
    (point : X → I → A → Bit) (used : I → Prop) (T : X → (A → Bit) → O → Bit) (cost : ℕ)
    (fits : Nat.card A + Nat.card O + 1 ≤ cost) (addresses : ∀ i, HasV W fun x => point x i)
    (entries : ∀ i, used i → HasV W fun x => T x (point x i))
    (zero : ∀ x q, (¬ ∃ i, used i ∧ point x i = q) → T x q = fun _ => 0)
    (next : ∀ m', EmptyFrom (r + 1) m' →
      (∀ m'', OnlyChangesFrom (r + 1) m' m'' → HoldsTable [r] m'' T ∧ OnlyChangesFrom r m m'') →
      Attains μ H D h d c W m' v) :
    Attains μ H D h d (c + Nat.card I * cost) W m v := by
  refine fill_table (fun m c => Attains μ H D h d c W m v) (name := [r]) point used T
    (fun _ _ _ => Attains.mono) ?_ zero (fun x u => empty x r u le_rfl) fun m' stored same => ?_
  · exact fun i isUsed _ _ c stored rest =>
      (Attains.put stored (addresses i) (entries i isUsed) rest).mono (Nat.add_le_add_left fits c)
  refine next m' (fun x i u above => (same x _ (by simp; omega)).trans (empty x i u (by omega)))
    fun m'' same' => ⟨stored.of_unchanged fun x _ => same' x _ fun i above => by simp; omega, fun x p other => ?_⟩
  exact (same' x p fun i above => other i (by omega)).trans (same x p (other r le_rfl))

/-! ## Hashing -/

/-- From the wires `W` on, the program can evaluate the hash function `H'` at the cost `h + 2 ^ 13`. -/
def CanHash (μ : (X → ℚ) → ℚ) (H : X → Hash lm) (D : X → K → (C → Bit) → Option (Fin 320) → Bit)
    (h d : ℕ) (W : Wires X) (m : X → Memory) (H' : X → Hash lm) : Prop :=
  ∀ V (q : X → HashInput lm → Bit), Later W V → HasV V q →
    CanCompute μ H D h d (h + 2 ^ 13) V m fun x => H' x (q x)

namespace CanHash
variable {H' : X → Hash lm}

theorem later {V : Wires X} (can : CanHash μ H D h d W m H') (since : Later W V) :
    CanHash μ H D h d V m H' :=
  fun V' q since' => can V' q fun g => since' (since g)

/-- Then it can run a circuit that queries `H'`. -/
theorem circuit (can : CanHash μ H D h d W m H') (unused : Memory)
    (N : Program (HashInput lm) (Fin 1088) O J) (isCircuit : IsCircuit N) {s : X → J → Bit}
    (input : HasV W s) :
    CanCompute μ H D h d (N.cost (h + 2 ^ 13)) W m fun x => N.run (H' x) (s x) unused := by
  induction N generalizing W with
  | out w => exact .of_hasV fun _ => input _
  | gate op a b N ih =>
    refine fun c v next =>
      Attains.gates (c := c + N.cost (h + 2 ^ 13)) ((input a).op op (input b)) fun V since result => ?_
    exact ih (can.later since) isCircuit (hasV_prepend (result _ rfl) (hasV_later input since)) c v
      fun V' since' => next V' fun g => since' (since g)
  | load | store => exact (isCircuit : False).elim
  | hash σ N ih =>
    exact (can W (fun x => s x ∘ σ) id fun _ => input _).bind fun V since answer =>
      ih (can.later since) isCircuit (hasV_append answer (hasV_later input since))

/-- So it can encrypt. -/
theorem encrypt (can : CanHash μ H D h d W m H') {P : Encryption lm}
    (encryption : P.EncryptionCost (h + 2 ^ 13) c) {seed : X → Bytes40} {pk : X → P.Pk → Bit}
    {w : X → SaltAndMessage lm → Bit} (hseed : HasV W seed) (hpk : HasV W pk) (hw : HasV W w) :
    CanCompute μ H D h d c W m fun x =>
      P.encryptWith (H' x) (seed x) (pk x) (P.coins (H' x) (seed x) (w x)) (w x) := by
  obtain ⟨N, isCircuit, cheap, computes⟩ := encryption
  simpa only [computes] using
    (can.circuit (fun _ => []) N isCircuit (hasV_append hseed (hasV_append hpk hw))).mono cheap

omit [KeyLength] in
theorem hasV_hashInput {seed : X → Bytes40} {y : X → Fin 256 → Bit} (hseed : HasV W seed) (hy : HasV W y)
    (use j : ℕ) (w : SaltAndMessage lm → Bit) : HasV W fun x => hashInput use j (seed x) (y x) w :=
  hasV_append (hasV_append (hasV_append (fun _ => .const _) hseed) hy) fun _ => .const _

omit [KeyLength] in
theorem hasV_piece {block : X → Block} (has : HasV W block) (start : ℕ) :
    HasV W fun x => piece start (block x) := fun i => by
  show Has W fun x => if i.1 < 208 then bitAt (block x) (start + i) else 0
  split
  · exact Gates.has_bit has _
  · exact .const _

/-- It can follow a hash chain, and add up the shares on the way. -/
theorem chain {seed : X → Bytes40} (hseed : HasV W seed) (w : SaltAndMessage lm → Bit) {step : ℕ}
    (can : ∀ V (q : X → HashInput lm → Bit), HasV V q → CanCompute μ H D h d step V m fun x => H' x (q x))
    (n : ℕ) : CanCompute μ H D h d (n * (step + 256)) W m fun x =>
      Sum.elim (link (H' x) (seed x) w n) (chainSum (H' x) (seed x) w n) := by
  induction n with
  | zero => exact .of_hasV (hasV_append (fun _ => .const 0) fun _ => .const 0)
  | succ n ih =>
    refine (ih.bind (n' := 0 + Nat.card (Fin 256) * 1 + step) fun V₁ later₁ sofar => ?_).mono
      (by rw [Nat.card_fin, Nat.succ_mul n]; omega)
    refine (can V₁ _ (hasV_hashInput (y := fun x => link (H' x) (seed x) w n) (hasV_later hseed later₁)
      (fun i => sofar (inl i)) 6 n w)).bind fun V₂ later₂ block => ?_
    refine (CanCompute.of_gates (Cost.vec (v := fun x => chainSum (H' x) (seed x) w (n + 1)) fun i =>
      (later₂ (sofar (inr i))).op (· + ·) (hasV_piece block 208 i))).bind fun V₃ later₃ total => ?_
    exact .of_hasV (hasV_append (hasV_later (hasV_piece block 0) later₃) total)

end CanHash

section
variable {p : (HashInput lm → Bit) → Prop} {H₁ : Hash lm} (short : lm ≤ 320)
  (fixed : HoldsTable [2] m fun _ => fixedValues p H₁)
include short fixed

/-- Look up an input, ask the hash function too, and take the fixed value if there is one. -/
theorem hash_through_table {q : X → HashInput lm → Bit} (query : HasV W q) :
    CanCompute μ H D h d (h + 4482) W m fun x => replaceOn p H₁ (H x) (q x) := by
  intro c v next
  refine Attains.mono (c := c + Nat.card (Fin 1088) * (0 + 1 + 1) + h +
    (Nat.card (HashInput lm) + Nat.card (Option (Fin 1088)) + 1)) ?_ (by count_bits)
  refine Attains.get fixed query fun V₁ later₁ entry => Attains.hash (hasV_later query later₁) ?_
  refine Attains.gates (Cost.vec (v := fun x => replaceOn p H₁ (H x) (q x)) fun i => ?_) fun V later answer =>
    next V (fun g => later ((later₁ g).imp_left .inl)) (hasV answer)
  -- The entry is zero if the value is not fixed, so two gates choose each bit.
  refine C1.congr (C1.op (· + ·) (Has.c1 ((entry (some i)).imp_left .inl))
    (Has.op (fun u v => if u = 1 then 0 else v) ((entry none).imp_left .inl) (.inl (.inr ⟨i, rfl⟩))))
    fun x => ?_
  unfold fixedValues replaceOn
  by_cases isFixed : p (q x) <;> simp [isFixed]

theorem canHash_through_table : CanHash μ H D h d W m fun x => replaceOn p H₁ (H x) :=
  fun _ _ _ query => (hash_through_table short fixed query).mono (by omega)

/-- The same function, spoiled so that an encryption gives the right tag only if the claimed sum of the
chain is right. -/
theorem canHash_spoiled {claim : X → Fin 256 → Bit} {wrong : X → Bit} (hclaim : HasV W claim)
    (hwrong : Has W wrong) : CanHash μ H D h d W m fun x => spoiledHash (replaceOn p H₁ (H x)) (claim x) (wrong x) := by
  intro V q since query
  refine ((hash_through_table short fixed query).bind (n' := 540) fun V' later answer => ?_).mono (by omega)
  exact .of_gates (spoilTag_cost (hasV_later hclaim fun g => later (since g)) (later (since hwrong))
    (hasV_later query later) answer)

end

/-! ## The attacker's hash queries -/

/-- The memory `[1]` holds entries from which the `log` of the hash queries can be read. -/
def HoldsLog (n : ℕ) (H : X → Hash lm) (m : X → Memory) (log : X → QueryTable lm) : Prop :=
  ∃ entries : X → StoredTable lm, HoldsTable [1] m entries ∧ log = fun x => readStored n (H x) (entries x)

omit [KeyLength] in
theorem HoldsLog.of_same {log} {m' : X → Memory} (holds : HoldsLog n H m log)
    (same : ∀ x u, m' x ([1], u) = m x ([1], u)) : HoldsLog n H m' log :=
  holds.imp fun _ h => ⟨h.1.of_unchanged same, h.2⟩

/-- The fields of a hash input in which the final hash has the salt and the pre-key. -/
def saltAndPreKey (q : HashInput lm → Bit) : Fin 256 ⊕ Fin 320 → Bit :=
  Sum.elim ((q ∘ inr) ∘ inl) (((q ∘ inl) ∘ inl) ∘ inr)

/-- **One hash query of the attacker.** The program sets a flag if the query is watched, computes the
answer, and enters the query in the log. -/
theorem handle_hash_query {p : (HashInput lm → Bit) → Prop} {H₁ : Hash lm} (short : lm ≤ 320)
    (fixed : HoldsTable [2] m fun _ => fixedValues p H₁) {watched : X → (Fin 256 ⊕ Fin 320 → Bit) → Prop}
    (hwatched : HoldsTable [3] m fun x q (_ : Unit) => bit (watched x q)) {log : X → QueryTable lm}
    (hlog : HoldsLog n (fun x => replaceOn p H₁ (H x)) m log) {caught : X → Prop}
    (flag : Has W fun x => bit (caught x)) {q : X → HashInput lm → Bit} (query : HasV W q)
    (next : ∀ V m', Later W V → HasV V (fun x => replaceOn p H₁ (H x) (q x)) →
      Has V (fun x => bit (caught x ∨ watched x (saltAndPreKey (q x)))) →
      HoldsLog n (fun x => replaceOn p H₁ (H x)) m'
        (fun x => recordQuery (log x) (addChainSum n (replaceOn p H₁ (H x)) (q x)) (replaceOn p H₁ (H x) (q x))) →
      OnlyChanges [1] m m' → Attains μ H D h d c V m' v) :
    Attains μ H D h d (c + (h + 2 ^ 13)) W m v := by
  obtain ⟨entries, stored, rfl⟩ := hlog
  refine Attains.mono (c := c + 2818 + (h + 4482) + 1 + (Nat.card (Fin 256 ⊕ Fin 320) + Nat.card Unit + 1)) ?_
    (by count_bits)
  refine Attains.get hwatched (u := fun x => saltAndPreKey (q x))
    (hasV_append (fun _ => query _) fun _ => query _) fun V₁ later₁ isWatched => ?_
  refine Attains.gates (n := 1) (B1.op Or ((later₁ flag).c1 (n := 0)) ((isWatched ()).c1 (n := 0)))
    fun V₂ later₂ flag' => ?_
  refine hash_through_table short fixed (hasV_later query fun g => later₂ (later₁ g)) _ _
    fun V later₃ answer => ?_
  have later : Later W V := fun g => later₃ (later₂ (later₁ g))
  refine (Attains.put stored (hasV_logAddress (hasV_later query later) answer)
    (hasV_logEntry (hasV_later query later) answer) fun m' logged same => ?_).mono
    (Nat.add_le_add_left (log_access short) c)
  exact next V m' later answer (later₃ (flag' _ rfl))
    ⟨fun x => storeQuery (entries x) (q x) (replaceOn p H₁ (H x) (q x)), logged, funext fun _ => readStored_storeQuery.symm⟩ same

end ShannonKEM.Transform.Simulator
