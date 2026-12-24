import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.TablesInMemory
/-!
# The solver can run the attacker at her own cost

The solver has neither a hash function nor a secret key. It draws hash values when they are first
asked for and keeps them in a table. It also keeps a log of the attacker's hash queries, and answers a
decapsulation query by looking up the tag, encrypting the message that it finds, and comparing. A third
table holds the ends of the hash chains of the challenge messages, so that one look-up detects a hit.

All this costs less than the attacker is charged for her queries. What is left is to fill the tables
at the start (`simulate_attacker`).

Each lemma below puts some steps in front of a program. Its hypothesis `next` describes the rest.
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
set_option maxRecDepth 20000
variable {X O A B I J K C Pk : Type} {y : X → O → Bit} {W : Wires X} {m : X → Memory}
  {c h d r lm n : ℕ} {v : ℚ} [Fintype A] [Fintype B]

namespace Simulator

/-! ## Reading and writing tables -/

section
variable {name : List ℕ} {tb : X → (A → Bit) → B → Bit} {u : X → A → Bit}

/-- Read an entry of a table. -/
theorem lookUp (stored : HoldsTable name m tb) (address : HasV W u) (cost : ℕ)
    (fits : Nat.card A + Nat.card B + 1 ≤ cost)
    (next : ∀ V, Later W V → HasV V (fun x => tb x (u x)) → CanOutput y (Has V) m c v) :
    CanOutput y (Has W) m (c + cost) v := by
  rw [← length_elements (α := A), ← length_elements (α := B)] at fits
  refine (CanOutput.load name (elements A) (elements B).length address fun V later word =>
    next V later fun w => ?_).mono (Nat.add_le_add_left fits c)
  exact funext (fun x => stored x (u x) w) ▸ word ⟨_, List.idxOf_lt_length_of_mem (enum_spec.2 w)⟩

/-- Overwrite an entry of a table. -/
theorem overwrite {z : X → B → Bit} (stored : HoldsTable name m tb) (address : HasV W u) (entry : HasV W z)
    (cost : ℕ) (fits : Nat.card A + Nat.card B + 1 ≤ cost)
    (next : ∀ m', HoldsTable name m' (fun x => Function.update (tb x) (u x) (z x)) →
      OnlyChanges name m m' → CanOutput y (Has W) m' c v) :
    CanOutput y (Has W) m (c + cost) v := by
  rw [← length_elements (α := A), ← length_elements (α := B)] at fits
  refine (CanOutput.store name (elements A) (elements B) address entry (next _ (fun x q w => ?_)
    fun x p other => ite_eq_right fun same => other (congrArg Prod.fst same))).mono
    (Nat.add_le_add_left fits c)
  show _ = Function.update (tb x) (u x) (z x) q w
  by_cases here : q = u x
  · rw [here, Function.update_self, ite_eq_left (by rfl)]
    simp [List.idxOf_lt_length_of_mem (enum_spec.2 w)]
  · rw [← addressOfBits, ite_eq_right fun same => here (addressOfBits_injective (Prod.mk.inj same).2), stored,
      Function.update_of_ne here]

/-- Write a table that is zero outside some fixed points. -/
theorem writeTable [Fintype I] (name : List ℕ) (point : I → A → Bit) (used : I → Prop)
    (T : X → (A → Bit) → B → Bit) (cost : ℕ) (fits : Nat.card A + Nat.card B + 1 ≤ cost)
    (entries : ∀ i, used i → HasV W fun x => T x (point i))
    (zero : ∀ x q, (¬ ∃ i, used i ∧ point i = q) → T x q = fun _ => 0)
    (empty : ∀ x u, m x (name, u) = [])
    (next : ∀ m', HoldsTable name m' T → OnlyChanges name m m' → CanOutput y (Has W) m' c v) :
    CanOutput y (Has W) m (c + Nat.card I * cost) v :=
  fill_table (fun m c => CanOutput y (Has W) m c v) (fun _ => point) used T (fun _ _ _ => CanOutput.mono)
    (fun i isUsed _ _ _ stored =>
      overwrite stored (u := fun _ => point i) (fun _ => .const _) (entries i isUsed) cost fits)
    zero empty next

end

/-! ## The hash function is drawn lazily -/

/-- The hash function that has the known values, and those of `H` elsewhere. -/
def lazyHash (known : KnownValues lm) (H : Hash lm) : Hash lm := fun q => storedOrFresh (known q) (H q)

theorem lazyHash_fixedValues (p : (HashInput lm → Bit) → Prop) (H₁ H : Hash lm) :
    lazyHash (fixedValues p H₁) H = replaceOn p H₁ H := by
  funext q
  unfold lazyHash fixedValues replaceOn
  split <;> rfl

/-- Drawing a value is the same as entering it among the known ones. -/
theorem lazyHash_update (known : KnownValues lm) (H : Hash lm) (q : HashInput lm → Bit) (z : Block) :
    lazyHash known (Function.update H q z) =
      lazyHash (Function.update known q fun o => o.elim 1 (storedOrFresh (known q) z)) H := by
  funext p
  by_cases here : p = q
  · rw [here, lazyHash, lazyHash, Function.update_self, Function.update_self]; rfl
  · simp only [lazyHash, Function.update_of_ne here]

variable {known : X → KnownValues lm} {own : X → Memory}

/-- Answer a hash query: look it up, take a fresh block if it is new, and write the answer back. The
fresh block is built into the program. `Ψ` is the success probability of the rest, given the hash function
and the answer. -/
theorem hash_lazily (short : lm ≤ 320) (stored : HoldsTable [r] m known) {q : X → HashInput lm → Bit}
    (query : HasV W q) (Ψ : X → Hash lm → Block → ℚ)
    (next : ∀ V m' known' answer, Later W V → HasV V answer → HoldsTable [r] m' known' →
      OnlyChanges [r] m m' →
      CanOutput y (Has V) m' c (avg fun x => avg fun H => Ψ x (lazyHash (known' x) H) (answer x))) :
    CanOutput y (Has W) m (c + 5700)
      (avg fun x => avg fun H => Ψ x (lazyHash (known x) H) (lazyHash (known x) H (q x))) := by
  refine (CanOutput.fix_coins (f := fun fresh x => avg fun H =>
    Ψ x (lazyHash (known x) (Function.update H (q x) fresh))
      (lazyHash (known x) (Function.update H (q x) fresh) (q x))) fun fresh => ?_).congr
    fun x => (avg_set (q x) _).trans (avg_comm _)
  refine CanOutput.mono (c := c + 2306 + Nat.card (Fin 1088) * 1 + 2306) ?_ (by count_bits)
  refine lookUp stored query 2306 (by count_bits) fun V₁ later₁ entry => ?_
  refine CanOutput.gates (Cost.vec (v := fun x => storedOrFresh (known x (q x)) fresh) fun i =>
    (entry none).op (fun u v => if u = 1 then v else fresh i) (entry (some i)))
    fun V₂ later₂ answer => ?_
  have later : Later W V₂ := fun g => later₂ (later₁ g)
  refine overwrite stored (hasV_later query later) (hasV_prepend (.const 1) (hasV answer)) 2306
    (by count_bits) fun m' stored' same => ?_
  refine (next V₂ m' _ _ later (hasV answer) stored' same).congr fun x => avg_congr fun H => ?_
  exact congrArg₂ (Ψ x) (lazyHash_update ..) (by rw [lazyHash, Function.update_self])

/-- Run a program `N` in the memories `r :: j :: _`. Its hash function is spoiled, so that an encryption
gives the right tag only if the claimed sum of the chain is right. -/
theorem run_subprogram (short : lm ≤ 320) (price : 6240 ≤ h) (j : ℕ) (Ψ : X → Hash lm → (C → Bit) → ℚ)
    {claim : X → Fin 256 → Bit} {wrong : X → Bit} (N : Program (HashInput lm) (Fin 1088) C J)
    {s : X → J → Bit} (input : HasV W s) (hclaim : HasV W claim) (hwrong : Has W wrong)
    (inside : ∀ x l u, m x (r :: j :: l, u) = own x (l, u)) (stored : HoldsTable [r] m known)
    (next : ∀ V m' known' output, Later W V → HasV V output → HoldsTable [r] m' known' →
      (∀ x p, p.1 ≠ [r] → (∀ l, p.1 ≠ r :: j :: l) → m' x p = m x p) →
      CanOutput y (Has V) m' c (avg fun x => avg fun H => Ψ x (lazyHash (known' x) H) (output x))) :
    CanOutput y (Has W) m (c + N.cost h) (avg fun x => avg fun H => Ψ x (lazyHash (known x) H)
      (N.run (spoiledHash (lazyHash (known x) H) (claim x) (wrong x)) (s x) (own x))) := by
  induction N generalizing W m own known with
  | out w => exact next W m known (fun x => s x ∘ w) id (fun _ => input _) stored fun _ _ _ _ => rfl
  | gate op a b N ih =>
    refine CanOutput.gates (c := c + N.cost h) ((input a).op op (input b)) fun V later result => ?_
    exact ih (hasV_prepend (result _ rfl) (hasV_later input later)) (hasV_later hclaim later)
      (later hwrong) inside stored fun V' m' known' z later' =>
        next V' m' known' z fun g => later' (later g)
  | load l address width N ih =>
    rw [Program.cost, ← Nat.add_assoc]
    refine CanOutput.load (r :: j :: l) address width input fun V later word => ?_
    simp only [inside] at word
    exact ih (hasV_append word (hasV_later input later)) (hasV_later hclaim later)
      (later hwrong) inside stored fun V' m' known' z later' =>
        next V' m' known' z fun g => later' (later g)
  | store l address word N ih =>
    rw [Program.cost, ← Nat.add_assoc]
    refine CanOutput.store (r :: j :: l) address word input input ?_
    refine ih (own := fun x p => if p = (l, address.map (s x)) then word.map (s x) else own x p)
      input hclaim hwrong (fun x l u => by simp [inside]) (stored.of_unchanged fun _ _ => ite_eq_right (by simp))
      fun V m' known' z later output stored' same => ?_
    exact next V m' known' z later output stored' fun x p notTable notOwn =>
      (same x p notTable notOwn).trans (ite_eq_right fun e => notOwn l (congrArg Prod.fst e))
  | hash σ N ih =>
    have query : HasV W fun x => s x ∘ σ := fun _ => input _
    refine CanOutput.mono (c := c + N.cost h + 540 + 5700) ?_ (by rw [Program.cost]; omega)
    refine hash_lazily short stored query (fun x H z => Ψ x H (N.run (spoiledHash H (claim x) (wrong x))
      (Sum.elim (spoilTag (claim x) (wrong x) (s x ∘ σ) z) (s x)) (own x)))
      fun V₁ m₁ known₁ z later₁ answer stored₁ same₁ => ?_
    refine CanOutput.gates (spoilTag_cost (hasV_later hclaim later₁) (later₁ hwrong) (hasV_later query later₁)
      answer) fun V₂ later₂ spoiled => ?_
    have later : Later W V₂ := fun g => later₂ (later₁ g)
    refine ih (hasV_append (hasV spoiled) (hasV_later input later)) (hasV_later hclaim later)
      (later hwrong) (fun x l u => (same₁ x _ (by simp)).trans (inside x l u)) stored₁
      fun V m' known' z later' output stored' same => ?_
    exact next V m' known' z (fun g => later' (later g)) output stored' fun x p notTable notOwn =>
      (same x p notTable notOwn).trans (same₁ x p notTable)

/-! ## Recognizing a hit -/

/-- The fields by which the end of a hash chain is recognized: the use, the seed, the sum of the
shares, the salt and the message. -/
abbrev EndFields (lm : ℕ) : Type := (Fin 8 ⊕ Fin 320 ⊕ Fin 208) ⊕ SaltAndMessage lm

/-- Their positions in a hash input. -/
def endPosition : EndFields lm → HashInput lm :=
  Sum.elim (Sum.elim (fun i => inl (inl (inl ⟨i, by omega⟩)))
    (Sum.elim (fun i => inl (inl (inr i))) fun i => inl (inr ⟨i, by omega⟩))) inr

/-- These fields at the end of the chain of length `n` for a seed, a salt and a message. -/
def chainEnd (n : ℕ) (H : Hash lm) (μ : Bytes40 × (SaltAndMessage lm → Bit)) : EndFields lm → Bit :=
  hashInput 5 0 μ.1 (chainSum H μ.1 μ.2 n) μ.2 ∘ endPosition

/-- A query is a hit exactly if it has the fields of the end of the chain. -/
theorem isHit_iff {H : Hash lm} {μ q} : EndsChain μ q ↔ chainEnd n H μ = addChainSum n H q ∘ endPosition := by
  unfold chainEnd
  constructor
  · rintro ⟨⟨seed, point⟩, use, cleared⟩
    rw [addChainSum, ite_eq_left use, seed, point]
    funext i
    rcases i with (i | i | i) | i
    · exact (use i).symm
    · exact (congrFun seed i).symm
    · exact ((congrArg (· + _) (clearSum_eq_self_iff.1 cleared ⟨i, by omega⟩ i.2)).trans (zero_add _)).symm
    · exact (congrFun point i).symm
  · intro same
    have use : HasUse 5 q := (hasUse_addChainSum (n := n) (H := H)).1 fun i => (congrFun same (inl (inl i))).symm
    rw [addChainSum, ite_eq_left use] at same
    have seed : seedField q = μ.1 := funext fun i => (congrFun same (inl (inr (inl i)))).symm
    have point : q ∘ inr = μ.2 := funext fun i => (congrFun same (inr i)).symm
    rw [seed, point] at same
    exact ⟨⟨seed, point⟩, use, clearSum_eq_self_iff.2 fun i inside =>
      (by decide : ∀ a b : Bit, b = a + b → a = 0) _ _ (congrFun same (inl (inr (inr ⟨i, inside⟩))))⟩

/-! ## One run of the attacker -/

/-- The memories of run number `r`, of which `j` have been spent on encryptions. -/
structure RunMemories (r j : ℕ) (m own : X → Memory) (known : X → KnownValues lm)
    (ends : (EndFields lm → Bit) → Prop) (log : X → StoredTable lm) : Prop where
  /-- The memories of later runs are empty. -/
  later_runs : ∀ x, MemoriesEmptyFrom (r + 1) (m x)
  /-- So are those of later encryptions. -/
  unused : ∀ x a l u, j + 3 ≤ a → m x (r :: a :: l, u) = []
  /-- The attacker has her own memories. -/
  attacker : ∀ x l u, m x (r :: 0 :: l, u) = own x (l, u)
  holds_known : HoldsTable [r] m known
  holds_ends : HoldsTable [r, 1] m fun _ q (_ : Unit) => bit (ends q)
  holds_log : HoldsTable [r, 2] m log

variable {j : ℕ} {m' : X → Memory} {ends : (EndFields lm → Bit) → Prop} {log : X → StoredTable lm}

/-- After some hashing, and perhaps an encryption. -/
theorem RunMemories.change_known {known' : X → KnownValues lm}
    (before : RunMemories r j m own known ends log) (stored : HoldsTable [r] m' known')
    (same : ∀ x p, p.1 ≠ [r] → (∀ l, p.1 ≠ r :: (j + 3) :: l) → m' x p = m x p) :
    RunMemories r (j + 1) m' own known' ends log where
  later_runs x i hi l u :=
    (same x _ (by simp; omega) (by simp; omega)).trans (before.later_runs x i hi l u)
  unused x a l u ha := (same x _ (by simp) (by simp; omega)).trans (before.unused x a l u (by omega))
  attacker x l u := (same x _ (by simp) (by simp)).trans (before.attacker x l u)
  holds_known := stored
  holds_ends := before.holds_ends.of_unchanged fun x _ => same x _ (by simp) (by simp)
  holds_log := before.holds_log.of_unchanged fun x _ => same x _ (by simp) (by simp)

/-- After an entry in the log. -/
theorem RunMemories.change_log {log' : X → StoredTable lm} (before : RunMemories r j m own known ends log)
    (stored : HoldsTable [r, 2] m' log') (same : OnlyChanges [r, 2] m m') :
    RunMemories r j m' own known ends log' where
  later_runs x i hi l u := (same x _ (by simp; omega)).trans (before.later_runs x i hi l u)
  unused x a l u ha := (same x _ (by simp; omega)).trans (before.unused x a l u ha)
  attacker x l u := (same x _ (by simp)).trans (before.attacker x l u)
  holds_known := before.holds_known.of_unchanged fun x _ => same x _ (by simp)
  holds_ends := before.holds_ends.of_unchanged fun x _ => same x _ (by simp)
  holds_log := stored

/-- After the attacker has written a word. -/
theorem RunMemories.change_own (before : RunMemories r j m own known ends log) (name : List ℕ)
    (address word : X → List Bit) :
    RunMemories r j (fun x p => if p = (r :: 0 :: name, address x) then word x else m x p)
      (fun x p => if p = (name, address x) then word x else own x p) known ends log where
  later_runs x i hi l u := (ite_eq_right (by simp; omega)).trans (before.later_runs x i hi l u)
  unused x a l u ha := (ite_eq_right (by simp; omega)).trans (before.unused x a l u ha)
  attacker x l u := by simp [before.attacker]
  holds_known := before.holds_known.of_unchanged fun _ _ => ite_eq_right (by simp)
  holds_ends := before.holds_ends.of_unchanged fun _ _ => ite_eq_right (by simp)
  holds_log := before.holds_log.of_unchanged fun _ _ => ite_eq_right (by simp)

/-- A program that reads a seed, a public key, a salt and a message, and returns a ciphertext. -/
abbrev Encrypter (lm : ℕ) (C Pk : Type) : Type 1 :=
  Program (HashInput lm) (Fin 1088) (HeaderPosition ⊕ C) (Fin 320 ⊕ Pk ⊕ SaltAndMessage lm)

/-- The simulator's answer to a decapsulation query: look up the salt and tag, encrypt, and compare. -/
def answerFromLog [Fintype C] (N : Encrypter lm C Pk) (label : LabelPosition → Bit) (seed : Bytes40) (pk : Pk → Bit)
    (H : Hash lm) (log : StoredTable lm) (ct : HeaderPosition ⊕ C → Bit) : Option (Fin 320) → Bit :=
  let entry := log (Sum.elim label (ct ∘ inl))
  replyFromEntry (entry ∘ inl) (N.run (spoiledHash H (entry ∘ inr) (ct (inl (inr 0)) + 1))
    (Sum.elim seed (Sum.elim pk (entryMessage (entry ∘ inl)))) (fun _ => []) = ct)

/-- This answer costs an encryption, a comparison, and less than one more hash query. -/
theorem decapsulate_from_log [Fintype C] (short : lm ≤ 320) (price : 2 ^ 14 ≤ h) (N : Encrypter lm C Pk)
    (label : LabelPosition → Bit) (seed : Bytes40) {pk : X → Pk → Bit} {ct : X → HeaderPosition ⊕ C → Bit} (hpk : HasV W pk)
    (hct : HasV W ct) (memories : RunMemories r j m own known ends log)
    (Ψ : X → Hash lm → (Option (Fin 320) → Bit) → ℚ)
    (next : ∀ V m' known' answer, Later W V → HasV V answer →
      RunMemories r (j + 1) m' own known' ends log →
      CanOutput y (Has V) m' c (avg fun x => avg fun H => Ψ x (lazyHash (known' x) H) (answer x))) :
    CanOutput y (Has W) m (c + (N.cost h + 2 * Nat.card C + h)) (avg fun x => avg fun H =>
      Ψ x (lazyHash (known x) H)
        (answerFromLog N label seed (pk x) (lazyHash (known x) H) (log x) (ct x))) := by
  let entry (x) := log x (Sum.elim label (ct x ∘ inl))
  refine CanOutput.mono (c := c + (2 * Nat.card (HeaderPosition ⊕ C) + 323) + N.cost h + 1 + 2818) ?_ (by count_bits)
  -- Look up the entry, and negate the first bit of the tag.
  refine lookUp memories.holds_log (u := fun x => Sum.elim label (ct x ∘ inl))
    (hasV_append (fun _ => .const _) fun _ => hct _) 2818 (log_access short) fun V₁ later₁ found => ?_
  refine CanOutput.gates (n := 1) (C1.un (n := 0) (· + 1) (later₁ (hct (inl (inr 0)))).c1)
    fun V₂ later₂ wrong => ?_
  have later : Later W V₂ := fun g => later₂ (later₁ g)
  have input : HasV V₂ fun x => Sum.elim seed (Sum.elim (pk x) (entryMessage (entry x ∘ inl))) :=
    hasV_append (fun _ => .const _) (hasV_append (hasV_later hpk later) fun _ => later₂ (found _))
  -- Encrypt.
  refine run_subprogram short (by omega) (j + 3)
    (fun x H again => Ψ x H (replyFromEntry (entry x ∘ inl) (again = ct x))) (claim := fun x => entry x ∘ inr)
    (own := fun _ _ => []) N input (fun _ => later₂ (found _)) (wrong _ rfl)
    (fun x l u => memories.unused x _ l u le_rfl) memories.holds_known
    fun V₃ m' known' again later₃ hagain stored same => ?_
  -- Compare.
  refine CanOutput.gates (reply_cost (entry := fun x => entry x ∘ inl) (fun _ => later₃ (later₂ (found _)))
    hagain (hasV_later hct fun g => later₃ (later g))) fun V later₄ answer => ?_
  exact next V m' known' _ (fun g => later₄ (later₃ (later g))) (hasV answer)
    (memories.change_known stored same)

/-- The rest `M` of the attacker scores a hit, or gives an output that satisfies `o`. -/
def Scores (n : ℕ) (label : K → LabelPosition → Bit) (encrypt : K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit)
    (ends : (EndFields lm → Bit) → Prop) (o : Bit → Prop) (H : Hash lm)
    (M : InnerAttacker lm K (HeaderPosition ⊕ C) J) (s : J → Bit) (own : Memory) (log : StoredTable lm) : Prop :=
  RunReaches (addChainSum n H) label encrypt (unchained n H) (fun q => ends (addChainSum n H q ∘ endPosition)) NoEvent NoEvent o M s own
    (readStored n H log)

/-- **Once the tables are filled, a run costs one step more than the attacker.** A flag records whether
she has `scored` so far. The rest of the solver succeeds with the probability `pay`, given the final
flag. -/
theorem run_attacker [Fintype C] (short : lm ≤ 320) (price : 2 ^ 14 ≤ h) (label : K → LabelPosition → Bit)
    (encrypt : X → Hash lm → K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit) (o : Bit → Prop)
    (pay : X → Prop → ℚ) (W₀ : Wires X)
    (encrypters : ∀ k, ∃ (N : Encrypter lm C Pk) (seed : Bytes40) (pk : X → Pk → Bit),
      N.cost h + 2 * Nat.card C + h ≤ d ∧ HasV W₀ pk ∧ ∀ x H log ct,
        answerFromTable label (encrypt x H) (readStored n H log) k ct = answerFromLog N (label k) seed (pk x) H log ct)
    (next : ∀ V m' (flag : X → Prop), Later W₀ V → Has V (fun x => bit (flag x)) →
      (∀ x, MemoriesEmptyFrom (r + 1) (m' x)) → CanOutput y (Has V) m' c (avg fun x => pay x (flag x)))
    (M : InnerAttacker lm K (HeaderPosition ⊕ C) J) {s : X → J → Bit} {scored : X → Prop} (since : Later W₀ W)
    (wires : HasV W s) (flag : Has W fun x => bit (scored x))
    (memories : RunMemories r j m own known ends log) :
    CanOutput y (Has W) m (c + 1 + M.cost h d) (avg fun x => avg fun H => pay x (scored x ∨
      Scores n label (encrypt x (lazyHash (known x) H)) ends o (lazyHash (known x) H) M (s x) (own x)
        (log x))) := by
  induction M generalizing W m own known log scored j with
  | out w =>
    have verdict : B1 1 W fun x => scored x ∨ o (s x w) :=
      C1.congr (flag.op (fun u v => bit (u = 1 ∨ o v)) (wires w)) fun x => by simp only [bit_one]
    refine CanOutput.gates (c := c) verdict fun V later result => ?_
    exact (next V m _ (fun g => later (since g)) (result _ rfl) memories.later_runs).congr fun x => by
      simp only [Scores, RunReaches, avg_const]
  | gate op a b M ih =>
    refine CanOutput.gates (c := c + 1 + M.cost h d) ((wires a).op op (wires b)) fun V later result => ?_
    exact ih (fun g => later (since g)) (hasV_prepend (result _ rfl) (hasV_later wires later))
      (later flag) memories
  | load name address width M ih =>
    rw [InnerAttacker.cost, ← Nat.add_assoc]
    refine CanOutput.load (r :: 0 :: name) address width wires fun V later word => ?_
    simp only [memories.attacker] at word
    exact ih (fun g => later (since g)) (hasV_append word (hasV_later wires later)) (later flag) memories
  | store name address word M ih =>
    rw [InnerAttacker.cost, ← Nat.add_assoc]
    exact CanOutput.store (r :: 0 :: name) address word wires wires (ih since wires flag
      (memories.change_own name (fun x => address.map (s x)) fun x => word.map (s x)))
  | hash σ M ih =>
    have query : HasV W fun x => s x ∘ σ := fun _ => wires _
    refine CanOutput.mono (c := c + 1 + M.cost h d + 2818 + 5700 + 1 + 1162) ?_
      (by rw [InnerAttacker.cost]; omega)
    -- See whether the query is a hit.
    refine lookUp memories.holds_ends (u := fun x => (s x ∘ σ) ∘ endPosition) (fun _ => wires _) 1162
      (by count_bits) fun V₁ later₁ isHit => ?_
    refine CanOutput.gates (n := 1) (B1.op Or ((later₁ flag).c1 (n := 0)) ((isHit ()).c1 (n := 0)))
      fun V₂ later₂ flag' => ?_
    -- Answer it.
    refine (hash_lazily short memories.holds_known (hasV_later query fun g => later₂ (later₁ g))
      (fun x H z => pay x ((scored x ∨ ends ((s x ∘ σ) ∘ endPosition)) ∨
        Scores n label (encrypt x H) ends o H M (Sum.elim z (s x)) (own x) (storeQuery (log x) (s x ∘ σ) z)))
      fun V m₁ known' z later₃ answer stored same => ?_).congr fun x => avg_congr fun H => congrArg _
      (by simp only [Scores, RunReaches, not_false_iff, true_and, _root_.or_assoc, addChainSum_addChainSum, unchained_addChainSum, readStored_storeQuery])
    have later : Later W V := fun g => later₃ (later₂ (later₁ g))
    have memories₁ := memories.change_known stored fun x p other _ => same x p other
    -- Enter it in the log.
    refine overwrite memories₁.holds_log (hasV_logAddress (hasV_later query later) answer)
      (hasV_logEntry (hasV_later query later) answer) 2818 (log_access short) fun m₂ logged same₂ => ?_
    exact ih (fun g => later (since g)) (hasV_append answer (hasV_later wires later))
      (later₃ (flag' _ rfl)) (memories₁.change_log logged same₂)
  | dec k σ M ih =>
    obtain ⟨N, seed, pk, charged, hpk, answers⟩ := encrypters k
    refine CanOutput.mono (c := c + 1 + M.cost h d + (N.cost h + 2 * Nat.card C + h)) ?_
      (by rw [InnerAttacker.cost]; omega)
    refine (decapsulate_from_log short price N (label k) seed (ct := fun x => s x ∘ σ)
      (hasV_later hpk since) (fun _ => wires _) memories
      (fun x H z => pay x (scored x ∨
        Scores n label (encrypt x H) ends o H M (Sum.elim z (s x)) (own x) (log x)))
      fun V m' known' z later answer memories' => ?_).congr fun x => avg_congr fun H => congrArg _
      (by simp only [Scores, RunReaches, _root_.false_or, answers])
    exact ih (fun g => later (since g)) (hasV_append answer (hasV_later wires later)) (later flag)
      memories'

/-! ## The chains of the challenge messages are drawn in advance -/

section
variable {S : ℕ} (n) (μ : Fin S → Bytes40 × (SaltAndMessage lm → Bit)) (H₁ H : Hash lm)

/-- The query for step `p.2` of the chain of message `p.1`. -/
def chainQuery (p : Fin S × Fin n) : HashInput lm → Bit :=
  hashInput 6 p.2 (μ p.1).1 (link H₁ (μ p.1).1 (μ p.1).2 p.2) (μ p.1).2

/-- The hash function `H`, with the chains of `H₁` for these messages. -/
def withChains : Hash lm := replaceOn (fun q => ∃ p, chainQuery n μ H₁ p = q) H₁ H

/-- It is a uniform function too. -/
theorem avg_withChains (f : Hash lm → ℚ) :
    avg f = avg fun H₁ => avg fun H => f (withChains n μ H₁ H) := by
  refine avg_replaceOn (fun H₁ q => ∃ p, chainQuery n μ H₁ p = q) (fun H₁ H => ?_) f
  have same : chainQuery n μ (withChains n μ H₁ H) = chainQuery n μ H₁ := funext fun p =>
    congrArg (hashInput 6 p.2 (μ p.1).1 · (μ p.1).2)
      (link_chainSum_congr p.2 fun j earlier => ite_eq_left ⟨(p.1, ⟨j, earlier.trans p.2.2⟩), rfl⟩).1
  exact congrArg (fun (queries : Fin S × Fin n → _) q => ∃ p, queries p = q) same

variable {planted : I → HashInput lm → Bit} (apart : ∀ i, ¬ HasUse 6 (planted i)) (values : I → Block)
include apart

theorem planted_ne_chainQuery (p : Fin S × Fin n) (i : I) : planted i ≠ chainQuery n μ H₁ p :=
  fun same => apart i (same ▸ (hasUse_hashInput (by decide)).2 rfl)

/-- Planted values do not disturb the chains. -/
theorem chainEnd_withChains (s : Fin S) :
    chainEnd n (Function.extend planted values (withChains n μ H₁ H)) (μ s) = chainEnd n H₁ (μ s) := by
  refine congrArg (hashInput 5 0 (μ s).1 · (μ s).2 ∘ endPosition) (link_chainSum_congr n fun j inside => ?_).2
  exact (extend_off (planted_ne_chainQuery n μ H₁ apart (s, ⟨j, inside⟩)) _ _).trans
    (ite_eq_left ⟨(s, ⟨j, inside⟩), rfl⟩)

omit apart in
/-- The values that are known at the start of a run: the planted ones, and those along the chains. -/
def initialValues (planted : I → HashInput lm → Bit) (values : I → Block) : KnownValues lm :=
  fixedValues (fun q => ∃ i, Sum.elim planted (chainQuery n μ H₁) i = q)
    (Function.extend planted values H₁)

omit apart in
theorem lazyHash_initialValues (distinct : ∀ a b, planted a = planted b → a = b) :
    lazyHash (initialValues n μ H₁ planted values) H =
      Function.extend planted values (withChains n μ H₁ H) := by
  rw [initialValues, lazyHash_fixedValues]
  funext q
  by_cases isPlanted : ∃ i, planted i = q
  · obtain ⟨i, rfl⟩ := isPlanted
    rw [extend_on distinct]
    exact (ite_eq_left ⟨inl i, rfl⟩).trans (extend_on distinct ..)
  rw [extend_off (not_exists.1 isPlanted), withChains, replaceOn, replaceOn, extend_off (not_exists.1 isPlanted)]
  by_cases onChain : ∃ p, chainQuery n μ H₁ p = q
  · rw [ite_eq_left onChain, ite_eq_left (Sum.exists.2 (.inr onChain))]
  · rw [ite_eq_right onChain, ite_eq_right fun either => (Sum.exists.1 either).elim isPlanted onChain]

/-- Their table is made of the planted values and constants. -/
theorem hasV_initialValues (distinct : ∀ a b, planted a = planted b → a = b) {values : X → I → Block}
    (hvalues : HasM W values) (i : I ⊕ Fin S × Fin n) :
    HasV W fun x => initialValues n μ H₁ planted (values x) (Sum.elim planted (chainQuery n μ H₁) i) := by
  have filled (x) : initialValues n μ H₁ planted (values x) (Sum.elim planted (chainQuery n μ H₁) i) = _ :=
    ite_eq_left ⟨i, rfl⟩
  simp only [filled]
  refine hasV_prepend (.const 1) ?_
  rcases i with i | p
  · simp only [Sum.elim_inl, extend_on distinct]
    exact hvalues i
  · simp only [Sum.elim_inr, extend_off (planted_ne_chainQuery n μ H₁ apart p)]
    exact fun _ => .const _

end
end Simulator

open Simulator in
/-- **The solver can use the attacker as a test.** From the test's input `u`, `G` gates compute her input
`view u` and the hash values that are planted. The test accepts if she queries the end of the hash chain
of a selected message, or if her output satisfies `o`. Beyond her own cost `T`, a run pays only for writing
the planted values and the chains into its tables. -/
theorem simulate_attacker [Fintype C] [Fintype I] {G S T : ℕ} (someWire : O) (short : lm ≤ 320) (price : 2 ^ 14 ≤ h)
    (E : InnerAttacker lm K (HeaderPosition ⊕ C) J) (hT : E.cost h d ≤ T) (label : K → LabelPosition → Bit)
    (encrypt : (O → Bit) → Hash lm → K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit)
    (selected : Fin S → Prop) (μ : Fin S → Bytes40 × (SaltAndMessage lm → Bit)) (o : Bit → Prop)
    (planted : I → HashInput lm → Bit) (distinct : ∀ a b, planted a = planted b → a = b)
    (apart : ∀ i, ¬ HasUse 5 (planted i) ∧ ¬ HasUse 6 (planted i)) (values : (O → Bit) → I → Block)
    (view : (O → Bit) → J → Bit) (prepared : Cost G (vec id) (both (vec view) (ent values)))
    (encrypters : ∀ k, ∃ (N : Program (HashInput lm) (Fin 1088) (HeaderPosition ⊕ C) (Fin 320 ⊕ Pk ⊕ SaltAndMessage lm))
      (seed : Bytes40) (pk : Pk → J), N.cost h + 2 * Nat.card C + h ≤ d ∧
      ∀ u H log ct, answerFromTable label (encrypt u (unchained n H)) (readStored n H log) k ct =
        replyFromEntry (log (Sum.elim (label k) (ct ∘ inl)) ∘ inl)
          (N.run (spoiledHash H (log (Sum.elim (label k) (ct ∘ inl)) ∘ inr) (ct (inl (inr 0)) + 1))
            (Sum.elim seed (Sum.elim (view u ∘ pk) (entryMessage (log (Sum.elim (label k) (ct ∘ inl)) ∘ inl))))
            (fun _ => []) = ct)) :
    CanSimulate (fun H u => RunReaches (addChainSum n (Function.extend planted (values u) H)) label
        (encrypt u (Function.extend planted (values u) H)) (Function.extend planted (values u) H)
        (fun q => ∃ s, selected s ∧ EndsChain (μ s) q) NoEvent NoEvent o E (view u) (fun _ => []) fun _ _ => 0)
      (T + Nat.card I * 2306 + S * (n * 2306 + 1162) + G + 3) := by
  intro X O' y W u m r c pay input blank next
  have empty (l x a) : m x (r :: l, a) = [] := blank x r le_rfl l a
  have offChain (i) := (apart i).2
  -- The chains are drawn first, and built into the program.
  refine (CanOutput.fix_coins fun H₁ => ?_).congr fun x => (avg_unchained n _).trans (avg_withChains n μ _)
  let ends (q) := ∃ s, selected s ∧ chainEnd n H₁ (μ s) = q
  have total : c + 1 + E.cost h d + Nat.card (I ⊕ Fin S × Fin n) * 2306 + Nat.card (Fin S) * 1162 + G + 2 ≤
      c + (T + Nat.card I * 2306 + S * (n * 2306 + 1162) + G + 3) := by
    simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]
    linarith
  refine (CanOutput.with_constants (input someWire) ?_).mono total
  -- Compute her input and the planted values.
  have gates : Cost G W (both (vec fun x => view (u x)) (ent fun x => values (u x))) := by
    refine prepared.pull u (fun _ ⟨i, e⟩ => e ▸ .inl (input i)) ?_
    rintro _ (⟨i, e⟩ | ⟨i, j, e⟩)
    exacts [⟨_, .inl ⟨i, rfl⟩, e⟩, ⟨_, .inr ⟨i, j, rfl⟩, e⟩]
  refine CanOutput.gates gates fun V later made => ?_
  have hview : HasV V fun x => view (u x) := fun i => made _ (.inl ⟨i, rfl⟩)
  have hvalues : HasM V fun x => values (u x) := fun i j => made _ (.inr ⟨i, j, rfl⟩)
  -- Write the ends of the chains, and then the known hash values.
  refine writeTable [r, 1] (fun s => chainEnd n H₁ (μ s)) selected (fun _ q (_ : Unit) => bit (ends q))
    1162 (by count_bits) (fun _ _ _ => .const _) (fun _ _ other => funext fun _ => ite_eq_right other)
    (empty _) fun m₁ holds_ends same₁ => ?_
  refine writeTable [r] (Sum.elim planted (chainQuery n μ H₁)) (fun _ => True)
    (fun x => initialValues n μ H₁ planted (values (u x))) 2306 (by count_bits)
    (fun i _ => hasV_initialValues n μ H₁ offChain distinct hvalues i)
    (fun _ _ other => ite_eq_right fun ⟨i, e⟩ => other ⟨i, trivial, e⟩)
    (fun x a => (same₁ x _ (by simp)).trans (empty _ x a)) fun m₂ holds_known same₂ => ?_
  have same (x p notKnown notEnds) := (same₂ x p notKnown).trans (same₁ x p notEnds)
  have memories : RunMemories r 0 m₂ (fun _ _ => []) _ ends fun _ _ _ => 0 :=
    { later_runs x i hi l a :=
        (same x _ (by simp; omega) (by simp; omega)).trans (blank x i (by omega) l a)
      unused x i l a hi := (same x _ (by simp) (by simp; omega)).trans (empty _ x a)
      attacker x l a := (same x _ (by simp) (by simp)).trans (empty _ x a)
      holds_known
      holds_ends := holds_ends.of_unchanged fun x _ => same₂ x _ (by simp)
      holds_log := holds_zeros fun x a => (same x _ (by simp) (by simp)).trans (empty _ x a) }
  -- Run the attacker.
  refine (run_attacker (n := n) (Pk := Pk) short price label (fun x H => encrypt (u x) (unchained n H)) o pay V
    (fun k => ?_) (fun _ m' flag later' => next _ m' flag fun _ g => later' (later (.inl g))) E
    (scored := fun _ => False) id hview (.const _) memories).congr
    fun x => avg_congr fun H => congrArg _ ?_
  · obtain ⟨N, seed, pk, charged, answers⟩ := encrypters k
    exact ⟨N, seed, fun x => view (u x) ∘ pk, charged, fun _ => hview _, fun x => answers (u x)⟩
  -- She sees the right hash function, and the table of the ends recognizes her hits.
  rw [_root_.false_or, lazyHash_initialValues n μ H₁ H _ distinct, Scores, readStored_empty]
  dsimp only
  rw [← unchained_extend apart, addChainSum_unchained]
  refine congrArg (fun hits => RunReaches _ label _ _ hits NoEvent NoEvent o E _ _ _)
    (funext fun q => propext (exists_congr fun s => and_congr_right fun _ => ?_))
  rw [← chainEnd_withChains n μ H₁ H offChain (values (u x))]
  exact isHit_iff

end ShannonKEM.Transform
