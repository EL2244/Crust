import ShannonKEM.ClassicalSecurity.FinalHash.LongHash
import ShannonKEM.GeneralForm.Corruptions
import ShannonKEM.Specification.EncryptionCircuit.Relabel
/-!
# Running a chosen-ciphertext attacker inside the inner game

The inner game deals in core ciphertexts and pre-keys. Whoever has these can relabel the ciphertext and
derive the shared key herself. So an inner attacker can prepare the challenges of a chosen-ciphertext
attacker and answer her decapsulation queries, at no more than the price that she pays for them.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Cca
open Classical Sum
variable {X K C J I B : Type} [Fintype B] {lm h h' d d' c e p : ℕ} {Λ : (X → ℚ) → ℚ} {H : X → Hash lm}
  {D : X → K → (C → Bit) → Option (Fin 320) → Bit} {W : Wires X}

/-- One subroutine for each index in the list `L`. The other rows of the result are those of `κ`. -/
theorem supplies_all {O : Type} {n : ℕ} {val : X → LongHash B → I → O → Bit} (L : List I) :
    ∀ (W : Wires X) (κ : X → I → O → Bit),
      (∀ i (V : Wires X), (∀ {g}, Has W g → Has V g) → Supplies Λ H D h d n V fun x G => val x G i) →
      HasM W κ → Supplies Λ H D h d (L.length * n) W fun x G (q : I × O) =>
        (if q.1 ∈ L then val x G q.1 else κ x q.1) q.2 := by
  induction L with
  | nil =>
    exact fun W κ _ rows => (Supplies.of_hasV (y := fun x (q : I × O) => κ x q.1 q.2)
      fun q => rows q.1 q.2).of_le (Nat.zero_le _) (by simp)
  | cons i L ih =>
    intro W κ run rows
    refine ((run i W id).andThen
      (fun x G y (q : I × O) => (if q.1 ∈ L then val x G q.1 else Function.update (κ x) i y q.1) q.2)
      fun V y old hy => ih V (fun x => Function.update (κ x) i (y x))
        (fun j V' old' => run j V' fun has => old' (old has)) fun j b => ?_).of_le
      (Nat.succ_mul ..).ge fun x G => funext fun ⟨j, b⟩ => ?_
    · by_cases same : j = i <;> simp only [Function.update_apply, same, ite_true, ite_false]
      exacts [hy b, old (rows j b)]
    · by_cases same : j = i <;> simp [same]

variable {P : Encryption lm} [P.RelabelPositions] {dig : LongHash B → P.Digest}

/-! ## Decapsulation from the inner oracle -/

/-- The pre-key `a` if the ciphertext is valid, and otherwise the secret `b` for implicit rejection. -/
def preKeyOrSecret (ok : Prop) (a b : Bytes40) : Bytes40 := if ok then a else b

/-- The validity bit and the shared key for the core ciphertext `c`. -/
def decapsAnswer (dig : P.Digest) (H : Hash lm) (seed : Bytes40) (pk : P.Pk → Bit) (z : Bytes40)
    (valid : Prop) (preKey : Bytes40) (c : P.Ciphertext → Bit) : DecapsAnswer → Bit :=
  fun o => o.elim (bit valid) (P.sharedKey dig H seed pk (preKeyOrSecret valid preKey z) c)

/-- The inner oracle `D` accepts the positions `π` of a core ciphertext, and its positions `ζ` are zero. -/
abbrev InnerValid (π : C → P.Ciphertext) (ζ : Fin p → P.Ciphertext)
    (D : (C → Bit) → Option (Fin 320) → Bit) (c : P.Ciphertext → Bit) : Prop :=
  D (c ∘ π) none = 1 ∧ ∀ i, c (ζ i) = 0

/-- The answer to a decapsulation query: undo Relabel, ask the inner oracle, and derive the key. -/
def decapsFromInner (dig : P.Digest) (H : Hash lm) (seed : Bytes40) (pk : P.Pk → Bit) (z : Bytes40)
    (π : C → P.Ciphertext) (ζ : Fin p → P.Ciphertext) (D : (C → Bit) → Option (Fin 320) → Bit)
    (c : P.Ciphertext → Bit) : DecapsAnswer → Bit :=
  let core := dig.relabel seed pk c
  decapsAnswer dig H seed pk z (InnerValid π ζ D core) (D (core ∘ π) ∘ some) core

omit [P.RelabelPositions] in
/-- Ask the inner oracle, test the zeros, and choose between the pre-key and the secret. -/
theorem Supplies.valid_and_preKey (π : C → P.Ciphertext) (ζ : Fin p → P.Ciphertext) (z : Bytes40) (k : K)
    {ct : X → P.Ciphertext → Bit} (hct : HasV W ct) :
    Supplies Λ H D h d (320 + (p * 2 + 1) + d) W fun x (_ : LongHash B) (o : Option (Fin 320)) =>
      o.elim (bit (InnerValid π ζ (D x k) (ct x)))
        (preKeyOrSecret (InnerValid π ζ (D x k) (ct x)) (D x k (ct x ∘ π) ∘ some) z) := by
  let Valid (x) (y : Option (Fin 320) → Bit) := y none = 1 ∧ ∀ i, ct x (ζ i) = 0
  let result (x y) (o : Option (Fin 320)) := o.elim (bit (Valid x y)) (preKeyOrSecret (Valid x y) (y ∘ some) z)
  refine (Supplies.decryptionQuery k (q := fun x => ct x ∘ π) fun i => hct (π i)).andThen
    (fun x _ => result x) fun V y old hy => ?_
  have zeros := B1.all (fun i x => ct x (ζ i) = 0) fun i =>
    C1.un (n := 0) (fun b => bit (b = 0)) (old (hct (ζ i))).c1
  have valid := C1.congr (h := fun x => bit (Valid x (y x)))
    (C1.op (fun a b => bit (a = 1 ∧ b = 1)) (Has.c1 (n := 0) (hy none)) zeros)
    fun x => by simp only [bit_one, Valid]
  refine Supplies.after_gates (Cost.le valid (by rw [Nat.card_fin]; omega)) fun V₁ old₁ hvalid => ?_
  have choice := Cost.vec (v := fun x => preKeyOrSecret (Valid x (y x)) (y x ∘ some) z) fun i =>
    C1.congr (Has.op (fun a b => if a = 1 then b else z i) (hvalid _ rfl) (old₁ (hy (some i))))
      fun x => by by_cases valid : Valid x (y x) <;> simp [bit_one, preKeyOrSecret, valid]
  refine Supplies.after_gates (n' := 0) (n := 320) (choice.le (by rw [Nat.card_fin])) fun V₂ old₂ hkey => ?_
  exact Supplies.of_hasV (y := fun x => result x (y x))
    fun | none => old₂ (hvalid _ rfl) | some i => hasV hkey i

variable (l : CommutesWithMeans Λ) (hh : 2 * Nat.card B + 2 ^ 12 ≤ h') (dg : P.OracleDigestCost (fun _ G => G) dig h' e)
include l hh dg

/-- Relabel and the digest cost `e` together. The digest is that of the relabelled ciphertext if `b` is
true, as the recipient needs it, and otherwise that of `ct`, as the sender does. -/
theorem Supplies.relabel_and_digest (b : Bool) {seed : X → Bytes40} {pk : X → P.Pk → Bit} {ct : X → P.Ciphertext → Bit}
    (hseed : HasV W seed) (hpk : HasV W pk) (hct : HasV W ct) :
    Supplies Λ H D h d e W fun x G => Sum.elim ((dig G).relabel (seed x) (pk x) (ct x))
      (dig G (Sum.elim (seed x) (Sum.elim (pk x)
        (bif b then (dig G).relabel (seed x) (pk x) (ct x) else ct x)))) := by
  obtain ⟨M, N, ⟨circuitM, circuitN⟩, cost, computes⟩ := dg
  let input (x pkh) :=
    Sum.elim pkh (Sum.elim (seed x) (Sum.elim (pk x) (bif b then P.flip pkh (ct x) else ct x)))
  -- Hash the public key, relabel, and compute the digest.
  refine ((Supplies.circuit l hh circuitM (s := fun x => Sum.elim (seed x) (pk x))
    fun | inl i => hseed i | inr i => hpk i).andThen (n' := 0 + N.cost h' + 512)
    (fun x G pkh => Sum.elim (P.flip pkh (ct x)) (N.run G (input x pkh) fun _ => []))
    fun V₁ pkh old₁ hpkh => ?_).of_le (by omega) fun x G => ?_
  · refine Supplies.after_gates (flip_cost hpkh fun i => old₁ (hct i)) fun V₂ old₂ relabelled => ?_
    have hinput : HasV V₂ fun x => input x (pkh x) := by
      rintro (i | i | i | i)
      · exact old₂ (hpkh i)
      · exact old₂ (old₁ (hseed i))
      · exact old₂ (old₁ (hpk i))
      · cases b
        exacts [old₂ (old₁ (hct i)), hasV relabelled i]
    exact (Supplies.circuit l hh circuitN hinput).andThen (fun x _ => Sum.elim (P.flip (pkh x) (ct x)))
      fun V₃ digest old₃ hdigest =>
        Supplies.of_hasV fun | inl i => old₃ (hasV relabelled i) | inr i => hdigest i
  · obtain ⟨pkh, digest⟩ := computes (H x) G fun _ => []
    rw [pkh, digest]
    rfl

/-- **A challenge**: the ciphertext as it is sent and the shared key, from the core ciphertext and the
pre-key `k`. -/
theorem Supplies.sent_and_sharedKey {seed k : X → Bytes40} {pk : X → P.Pk → Bit} {ct : X → P.Ciphertext → Bit}
    (hseed : HasV W seed) (hpk : HasV W pk) (hk : HasV W k) (hct : HasV W ct) :
    Supplies Λ H D h d (e + h) W fun x G => Sum.elim ((dig G).relabel (seed x) (pk x) (ct x))
      (P.sharedKey (dig G) (H x) (seed x) (pk x) (k x) (ct x)) := by
  let input (x) (y : P.Ciphertext ⊕ Fin 448 → Bit) : HashInput lm → Bit :=
    finalInput (k x) ((ct x ∘ inl) ∘ inl) (y ∘ inr)
  let result (y : P.Ciphertext ⊕ Fin 448 → Bit) (block : Block) :=
    Sum.elim (y ∘ inl) fun i : Fin keyBits => block ⟨i, by omega⟩
  refine ((Supplies.relabel_and_digest l hh dg false hseed hpk hct).andThen (n' := 0 + h)
    (fun x _ y => result y (H x (input x y))) fun V y old hy => ?_).of_le (by omega) fun _ _ => rfl
  have hinput : HasV V fun x => input x (y x) :=
    has_last (fun i => old (hk i)) (fun i => old (hct (inl (inl i)))) fun i => hy (inr i)
  exact (Supplies.hashQuery hinput).andThen (fun x _ => result (y x)) fun V' block old' hblock =>
    Supplies.of_hasV fun | inl i => old' (hy (inl i)) | inr _ => hblock _

/-- **A decapsulation query** takes the digest, one query to the inner oracle and the final hash. -/
theorem Supplies.decapsulation (π : C → P.Ciphertext) (ζ : Fin p → P.Ciphertext) (z : Bytes40) (k : K)
    (price : d' + (p * 2 + 1) + 320 + (e + h) ≤ d) {seed : X → Bytes40} {pk : X → P.Pk → Bit}
    {ct : X → P.Ciphertext → Bit} (hseed : HasV W seed) (hpk : HasV W pk) (hct : HasV W ct) :
    Supplies Λ H D h d' d W fun x G => decapsFromInner (dig G) (H x) (seed x) (pk x) z π ζ (D x k) (ct x) := by
  -- `y` has the core ciphertext and its digest, and `r` the validity bit and the chosen pre-key.
  let chosen (x) (y : P.Ciphertext ⊕ Fin 448 → Bit) (o : Option (Fin 320)) :=
    o.elim (bit (InnerValid π ζ (D x k) (y ∘ inl)))
      (preKeyOrSecret (InnerValid π ζ (D x k) (y ∘ inl)) (D x k ((y ∘ inl) ∘ π) ∘ some) z)
  let input (y : P.Ciphertext ⊕ Fin 448 → Bit) (r : Option (Fin 320) → Bit) : HashInput lm → Bit :=
    finalInput (r ∘ some) (((y ∘ inl) ∘ inl) ∘ inl) (y ∘ inr)
  let result (r : Option (Fin 320) → Bit) (block : Block) (o : DecapsAnswer) :=
    o.elim (r none) fun i => block ⟨i, by omega⟩
  refine ((Supplies.relabel_and_digest l hh dg true hseed hpk hct).andThen (n' := 0 + h + (320 + (p * 2 + 1) + d'))
    (fun x _ y => result (chosen x y) (H x (input y (chosen x y)))) fun V₁ y _ hy => ?_).of_le
    (by omega) fun _ _ => rfl
  refine (Supplies.valid_and_preKey π ζ z k (ct := fun x => y x ∘ inl) fun i => hy (inl i)).andThen
    (fun x _ r => result r (H x (input (y x) r))) fun V₂ r old₂ hr => ?_
  have hinput : HasV V₂ fun x => input (y x) (r x) :=
    has_last (fun i => hr (some i)) (fun _ => old₂ (hy _)) fun _ => old₂ (hy _)
  exact (Supplies.hashQuery hinput).andThen (fun x _ => result (r x)) fun V₃ block old₃ hblock =>
    Supplies.of_hasV fun | none => old₃ (hr none) | some _ => hblock _

/-- **The whole attacker** `E` is simulated within her own cost. Her wires hold `s`, and her memory `μ`
is kept under names that start with 0. -/
theorem attains_attacker_run (π : C → P.Ciphertext) (ζ : Fin p → P.Ciphertext) (z : K → Bytes40)
    (price : d' + (p * 2 + 1) + 320 + (e + h) ≤ d) (E : Attacker lm B K P.Ciphertext Unit J)
    {seed : X → K → Bytes40} {pk : X → K → P.Pk → Bit} {s : X → J → Bit} {m μ : X → Memory}
    {tb : X → LongHashTable B} (hs : HasV W s) (hseed : HasM W seed) (hpk : HasM W pk)
    (memory : ∀ x r u, m x (0 :: r, u) = μ x (r, u)) (table : HoldsTable [] m tb) :
    Attains Λ H D h d' (E.cost h h' d) W m fun x => avg fun G => ind (E.run (H x) (withDrawnValues (tb x) G)
      (fun k => decapsFromInner (dig (withDrawnValues (tb x) G)) (H x) (seed x k) (pk x k) (z k) π ζ (D x k))
      (s x) (μ x) () = 1) := by
  let oracles (x G k) := decapsFromInner (dig G) (H x) (seed x k) (pk x k) (z k) π ζ (D x k)
  induction E generalizing W m μ tb with
  | out σ => exact (Attains.out (hs (σ ()))).congr fun x => avg_const (ind (s x (σ ()) = 1))
  | gate op a b E ih =>
    exact Attains.gates ((hs a).op op (hs b)) fun V old result =>
      ih (s := fun x o => o.elim (op (s x a) (s x b)) (s x))
        (fun | none => result _ rfl | some i => old (hs i)) (hseed.up old) (hpk.up old) memory table
  | load r address n E ih =>
    refine Attains.load (0 :: r) address n hs ?_
    simp only [memory]
    exact ih (s := fun x => Sum.elim (fun i => (μ x (r, address.map (s x))).getD i 0) (s x))
      (fun | inl i => .inl (.inr ⟨i, rfl⟩) | inr i => (hs i).imp_left .inl)
      (hseed.up (·.imp_left .inl)) (hpk.up (·.imp_left .inl)) memory table
  | store r address word E ih =>
    exact Attains.store (0 :: r) address word hs hs <|
      ih (μ := fun x p => if p = (r, address.map (s x)) then word.map (s x) else μ x p) hs hseed hpk
        (fun x _ _ => by simp [memory]) (table.of_unchanged fun _ _ => ite_eq_right (by simp))
  | hash σ E ih =>
    exact Attains.hash (q := fun x => s x ∘ σ) (fun i => hs (σ i)) <|
      ih (s := fun x => Sum.elim (H x (s x ∘ σ)) (s x))
        (fun | inl i => .inl (.inr ⟨i, rfl⟩) | inr i => (hs i).imp_left .inl)
        (hseed.up (·.imp_left .inl)) (hpk.up (·.imp_left .inl)) memory table
  | long σ E ih =>
    refine Supplies.longHash l hh (q := fun x => s x ∘ σ) (fun i => hs (σ i)) m tb
      (fun x G y => ind (E.run (H x) G (oracles x G) (Sum.elim y (s x)) (μ x) () = 1)) _ table
      fun V m' tb' y old hy table' others => ?_
    exact ih (s := fun x => Sum.elim (y x) (s x)) (fun | inl i => hy i | inr i => old (hs i))
      (hseed.up old) (hpk.up old) (fun x r u => (others x _ (by simp)).trans (memory x r u)) table'
  | dec k σ E ih =>
    refine Supplies.decapsulation l hh dg π ζ (z k) k price (ct := fun x => s x ∘ σ) (hseed k) (hpk k)
      (fun i => hs (σ i)) m tb
      (fun x G y => ind (E.run (H x) G (oracles x G) (Sum.elim y (s x)) (μ x) () = 1)) _ table
      fun V m' tb' y old hy table' others => ?_
    exact ih (s := fun x => Sum.elim (y x) (s x)) (fun | inl i => hy i | inr i => old (hs i))
      (hseed.up old) (hpk.up old) (fun x r u => (others x _ (by simp)).trans (memory x r u)) table'

end ShannonKEM.Transform.Cca
