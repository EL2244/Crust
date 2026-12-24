import ShannonKEM.ClassicalSecurity.FinalHash.Attacker
import ShannonKEM.ClassicalSecurity.FinalHash.FreshKeys
import ShannonKEM.Specification.EncryptionCircuit.ChoosingOutputs
/-!
# From the pre-keys to the shared keys

Between the real shared keys and uniform ones we put a third case: the hashes of uniform pre-keys. An
attacker who tells that from the real keys is an attacker in the inner game (`near_hashedGame`). One who
tells it from uniform keys has guessed a pre-key (`near_freshGame`). Together these give
`ccaSecure_of_innerSecure`.

The ciphertexts of the chosen-ciphertext game may have `p` more bits than those of the inner game, which
are zeros. ShannonKEM has `p = 0`.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Cca
open Classical Sum Scheme
variable {X : Type} {lm h n p : ℕ} {P : Encryption lm}

/-! ## Zeros at the end of a ciphertext -/

/-- The positions of a padded ciphertext that come before the zeros. -/
def beforeZeros (P : Encryption lm) (p : ℕ) : P.withLongTag.Ciphertext → (pad P p).withLongTag.Ciphertext :=
  Sum.map id (Sum.map id inl)

/-- The positions of the zeros. -/
def zeroPosition (P : Encryption lm) (i : Fin p) : (pad P p).withLongTag.Ciphertext := inr (inr (inr i))

/-- A ciphertext, followed by `p` zeros. -/
def appendZeros (p : ℕ) (c : P.withLongTag.Ciphertext → Bit) : (pad P p).withLongTag.Ciphertext → Bit :=
  Sum.elim (c ∘ inl) (Sum.elim ((c ∘ inr) ∘ inl) (Sum.elim ((c ∘ inr) ∘ inr) fun _ => 0))

theorem appendZeros_eq_iff {a : P.withLongTag.Ciphertext → Bit}
    {c : (pad P p).withLongTag.Ciphertext → Bit} :
    appendZeros p a = c ↔ a = c ∘ beforeZeros P p ∧ ∀ i, c (zeroPosition P i) = 0 := by
  constructor
  · rintro rfl
    exact ⟨funext fun | inl _ | inr (inl _) | inr (inr _) => rfl, fun _ => rfl⟩
  · rintro ⟨rfl, zeros⟩
    exact funext fun
      | inl _ | inr (inl _) | inr (inr (inl _)) => rfl
      | inr (inr (inr i)) => (zeros i).symm

theorem hasV_appendZeros {W : Wires X} {c : X → P.withLongTag.Ciphertext → Bit} (hc : HasV W c) :
    HasV W fun x => appendZeros p (c x)
  | inl i => hc (inl i)
  | inr (inl i) => hc (inr (inl i))
  | inr (inr (inl i)) => hc (inr (inr i))
  | inr (inr (inr _)) => .const 0

/-- The re-encryption check rejects a ciphertext that does not end in zeros. -/
theorem decryptAndCheck_pad (H : Hash lm) (seed) (sk : P.Sk) (c : (pad P p).withLongTag.Ciphertext → Bit) :
    (pad P p).withLongTag.decryptAndCheck H seed sk c = if ∀ i, c (zeroPosition P i) = 0
      then P.withLongTag.decryptAndCheck H seed sk (c ∘ beforeZeros P p) else fun _ => 0 := by
  have compare (w) := appendZeros_eq_iff (c := c) (a := P.withLongTag.encryptWith H seed
    (P.withLongTag.publicKey (P.withLongTag.matrix H seed) sk) (P.withLongTag.coins H seed w) w)
  split_ifs with zeros
  · exact ite_congr (propext ((compare _).trans (and_iff_left zeros))) (fun _ => rfl) fun _ => rfl
  · exact ite_eq_right fun same => zeros ((compare _).1 same).2

/-- The zeros take one more gate in the circuit for an encryption. -/
theorem encryptionCost_pad {c : ℕ} (encryption : P.withLongTag.EncryptionCost h c) :
    (pad P p).withLongTag.EncryptionCost h (c + 1) := by
  obtain ⟨N, circuit, cost, run⟩ := encryption
  obtain ⟨M, circuit', cost', run'⟩ := remap (h := h) (O' := (pad P p).withLongTag.Ciphertext)
    (inl (inl 0)) (Sum.elim (fun i => some (inl i)) <| Sum.elim (fun i => some (inr (inl i))) <|
      Sum.elim (fun i => some (inr (inr i))) fun _ => none) N
  refine ⟨M, circuit' circuit, cost' ▸ Nat.succ_le_succ cost, fun H seed pk w m => (run' H _ m).trans ?_⟩
  exact funext fun
    | inl i => congrFun (run H seed pk w m) (inl i)
    | inr (inl i) => congrFun (run H seed pk w m) (inr (inl i))
    | inr (inr (inl i)) => congrFun (run H seed pk w m) (inr (inr i))
    | inr (inr (inr _)) => rfl

/-- Conversely, a circuit for the padded encryption sets the price of a query in the inner game. -/
theorem charged_of_encryptionCost_pad {c : ℕ} (encryption : (pad P p).withLongTag.EncryptionCost h c) :
    P.withLongTag.Charged h (c + 1 + 2 * Nat.card P.withLongTag.Ct + h) := by
  obtain ⟨N, -, cost, run⟩ := encryption
  obtain ⟨M, -, cost', run'⟩ := remap (h := h) (inl (inl 0)) (fun i => some (beforeZeros P p i)) N
  refine ⟨M, Nat.add_le_add_right (Nat.add_le_add_right (cost' ▸ Nat.succ_le_succ cost) _) _,
    fun H seed pk w => (run' H _ _).trans ?_⟩
  exact ((appendZeros_eq_iff (p := p) (a := P.withLongTag.encryptWith H seed pk
    (P.withLongTag.coins H seed w) w)).1 (run H seed pk w _).symm).1.symm

/-- The decapsulation oracle answers as the inner oracle does, whose answer is `r`. Both bar the
challenges `ct s` that were sent to this key. -/
theorem decapsOracle_pad {S : ℕ} (dig) (H : Hash lm) (seed z) (sk : P.Sk) (Sent : Fin S → Prop)
    (ct : Fin S → P.withLongTag.Ciphertext → Bit) (c) {r : Option (Fin 320) → Bit}
    (barred : (∃ s, Sent s ∧ ct s = c ∘ beforeZeros P p) → r = fun _ => 0)
    (allowed : (¬ ∃ s, Sent s ∧ ct s = c ∘ beforeZeros P p) →
      r = P.withLongTag.decryptAndCheck H seed sk (c ∘ beforeZeros P p)) :
    (pad P p).withLongTag.decapsOracle dig H seed sk z (∃ s, Sent s ∧ appendZeros p (ct s) = c) c =
      decapsAnswer dig H seed (P.withLongTag.publicKey (P.withLongTag.matrix H seed) sk) z
        (r none = 1 ∧ ∀ i, c (zeroPosition P i) = 0) (r ∘ some) c := by
  have check := decryptAndCheck_pad H seed sk c
  have valid : (¬ ∃ s, Sent s ∧ appendZeros p (ct s) = c) ∧
      (pad P p).withLongTag.decryptAndCheck H seed sk c none = 1 ↔
      r none = 1 ∧ ∀ i, c (zeroPosition P i) = 0 := by
    by_cases zeros : ∀ i, c (zeroPosition P i) = 0
    · rw [check, ite_eq_left zeros]
      simp only [appendZeros_eq_iff, and_iff_left zeros]
      by_cases challenge : ∃ s, Sent s ∧ ct s = c ∘ beforeZeros P p
      · rw [barred challenge]
        exact iff_of_false (fun h => h.1 challenge) zero_ne_one
      · rw [allowed challenge, and_iff_right challenge]
    · rw [check, ite_eq_right zeros]
      exact iff_of_false (fun h => zero_ne_one h.2) fun h => zeros h.2
  unfold Encryption.decapsOracle decapsAnswer Encryption.decaps bit preKeyOrSecret
  by_cases accepted : r none = 1 ∧ ∀ i, c (zeroPosition P i) = 0
  · have preKey : (pad P p).withLongTag.decryptAndCheck H seed sk c = r := by
      rw [check, ite_eq_left accepted.2, allowed fun challenge => by simp [barred challenge] at accepted]
    simp only [ite_eq_left accepted, ite_eq_left (valid.2 accepted)]
    rw [preKey]
    rfl
  · simp only [ite_eq_right accepted, ite_eq_right (mt valid.1 accepted)]
    rfl

attribute [local irreducible] avg
set_option exponentiation.threshold 1000

theorem avg_comm_sixth {A B C D E Z : Type} (f : A → B → C → D → E → Z → ℚ) :
    (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun z => f a b c d e z) =
    avg fun z => avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => f a b c d e z := by
  simp only [avg_comm (β := Z)]

/-! ## The three games -/

/-- What an attacker in the inner game has: the hash function, the decryption oracles and her input. -/
structure InnerView (P : Encryption lm) (K : Type) (U S : ℕ) where
  H : Hash lm
  oracle : K → (P.withLongTag.Ciphertext → Bit) → Option (Fin 320) → Bit
  seen : P.withLongTag.InnerInput U S → Bit

/-- The two halves of each key seed, and the salt and message of each ciphertext. -/
abbrev SeedsAndMessages (lm U S : ℕ) : Type :=
  (Fin U → Bytes40) × (Fin U → Bytes40) × (Fin S → SaltAndMessage lm → Bit)

/-- What is fixed in a chosen-ciphertext attack. The fields are named as in `ccaGame`. -/
structure FixedAttack (P : Encryption lm) (p n U S : ℕ) (B K : Type) where
  φ : (Fin n → Block) → P.Sk
  dig : LongHash B → (pad P p).withLongTag.Digest
  dest : Fin S → Fin U
  who : K → Fin U
  E : Attacker lm B K (pad P p).withLongTag.Ciphertext Unit ((pad P p).withLongTag.AttackerInput U S)

namespace FixedAttack
variable {U S h' d d' e T : ℕ} {B K : Type} (A : FixedAttack P p n U S B K)
  (z : Fin U → Bytes40) (G : LongHash B) (ω : SeedsAndMessages lm U S) (H : Hash lm)

def seed (u : Fin U) : Bytes40 := first40 (hashStream H 4 1 (ω.1 u) (zeroPad (ω.2.1 u)) 0)

def sk (u : Fin U) : P.Sk := A.φ fun j => hashStream H 4 (n + 1) (ω.1 u) (zeroPad (ω.2.1 u)) j.succ

def pk (u : Fin U) : P.withLongTag.Pk → Bit :=
  P.withLongTag.publicKey (P.withLongTag.matrix H (seed ω H u)) (A.sk ω H u)

/-- The sender's randomness for challenge `s`. -/
def coins (s : Fin S) := P.withLongTag.coins H (seed ω H (A.dest s)) (ω.2.2 s)

/-- Its core ciphertext. -/
def ct (s : Fin S) : P.withLongTag.Ciphertext → Bit :=
  P.withLongTag.encryptWith H (seed ω H (A.dest s)) (A.pk ω H (A.dest s)) (A.coins ω H s) (ω.2.2 s)

/-- The oracles of the inner game. -/
def innerOracle (k : K) (c : P.withLongTag.Ciphertext → Bit) : Option (Fin 320) → Bit :=
  if ∃ s, A.dest s = A.who k ∧ A.ct ω H s = c then fun _ => 0
  else P.withLongTag.decryptAndCheck H (seed ω H (A.who k)) (A.sk ω H (A.who k)) c

/-- The attacker's input and oracles, made from those of the inner game, the secrets `z` for implicit
rejection and the long hash `G`. -/
def surroundings :
    Surroundings lm K (pad P p).withLongTag.Ciphertext ((pad P p).withLongTag.AttackerInput U S) S :=
  let relabel u := (A.dig G).relabel (seed ω H u) (A.pk ω H u)
  let digest u c := A.dig G (Sum.elim (seed ω H u) (Sum.elim (A.pk ω H u) c))
  let valid k c := InnerValid (beforeZeros P p) (zeroPosition P) (A.innerOracle ω H k) (relabel (A.who k) c)
  { input keys := Sum.elim
      (Sum.elim (fun (u, i) => Sum.elim (seed ω H u) (A.pk ω H u) i)
        fun (s, i) => Sum.elim (relabel (A.dest s) (appendZeros p (A.ct ω H s))) (keys s) i)
      fun q => z q.1 q.2
    digest s := digest (A.dest s) (appendZeros p (A.ct ω H s))
    point k c :=
      let core := relabel (A.who k) c
      finalInput (preKeyOrSecret (valid k c) (A.innerOracle ω H k (core ∘ beforeZeros P p) ∘ some) (z (A.who k)))
        ((core ∘ inl) ∘ inl) (digest (A.who k) core)
    answer k c block o := o.elim (bit (valid k c)) fun i => block ⟨i, by omega⟩ }

/-- The indicator that she accepts, given these keys. -/
def accepts (keys : Fin S → SharedKey) : ℚ := ind ((A.surroundings z G ω H).Accepts A.E H G keys)

/-- The shared keys that are derived from the pre-keys `κ`. -/
def derivedKeys (κ : Fin S → Bytes40) : Fin S → SharedKey :=
  (A.surroundings z G ω H).hashedKeys H κ fun s => ω.2.2 s ∘ inl

/-- The real pre-keys, or else the strings `κ`. -/
def preKeys (real : Prop) (κ : Fin S → Bytes40) (s : Fin S) : Bytes40 :=
  if real then first40 (A.coins ω H s 0) else κ s

/-- The probability that she accepts keys that are derived from real or from uniform pre-keys. -/
def hashedGame (real : Prop) : ℚ :=
  avg fun G => avg fun ω => avg fun κ => avg fun H =>
    A.accepts z G ω H (A.derivedKeys z G ω H (A.preKeys ω H real κ))

/-- The probability that she accepts uniform keys. -/
def freshGame : ℚ := avg fun G => avg fun ω => avg fun keys => avg fun H => A.accepts z G ω H keys

/-- The chosen-ciphertext game itself. -/
def givenGame (real : Prop) : ℚ :=
  (pad P p).withLongTag.ccaGame A.dig A.φ A.dest A.who
    (fun H G D y => ind (A.E.run H G D y (fun _ => []) () = 1)) real

theorem givenGame_eq (real : Prop) : A.givenGame real =
    avg fun z => avg fun G => avg fun ω => avg fun fresh : Fin S → SharedKey => avg fun H =>
      A.accepts z G ω H fun s =>
        if real then A.derivedKeys z G ω H (fun s => first40 (A.coins ω H s 0)) s else fresh s := by
  simp only [avg_prod]
  refine Eq.trans (avg_congr fun G => ?_) (avg_comm _)
  refine Eq.trans (avg_congr fun a => ?_) (avg_comm _)
  refine Eq.trans (avg_congr fun b => ?_) (avg_comm _)
  refine avg_congr fun z => avg_congr fun w => avg_congr fun fresh => avg_congr fun H => ?_
  have same {D D' y y'} (oracles : D = D') (input : y = y') :
      ind (A.E.run H G D y (fun _ => []) () = 1) = ind (A.E.run H G D' y' (fun _ => []) () = 1) := by
    rw [oracles, input]
  refine same (funext₂ fun k c => ?_) rfl
  let ω := (a, b, w)
  let core := (A.dig G).relabel (seed ω H (A.who k)) (A.pk ω H (A.who k)) c
  exact decapsOracle_pad (A.dig G) H (seed ω H (A.who k)) (z (A.who k)) (A.sk ω H (A.who k))
    (A.dest · = A.who k) (A.ct ω H) core (r := A.innerOracle ω H k (core ∘ beforeZeros P p))
    (fun barred => ite_eq_left barred) fun allowed => ite_eq_right allowed

theorem givenGame_true : A.givenGame True = avg fun z => A.hashedGame z True := by
  unfold hashedGame preKeys
  simp only [givenGame_eq, ite_true, avg_const]

theorem givenGame_false : A.givenGame False = avg fun z => A.freshGame z := by
  simp only [givenGame_eq, ite_false, freshGame]

/-! ## Real against uniform pre-keys -/

/-- The mean of `f` over the views of the inner game. -/
def innerMean (real : Prop) (f : InnerView P K U S → ℚ) : ℚ :=
  avg fun ω => avg fun κ => avg fun H => f ⟨H, A.innerOracle ω H,
    Sum.elim (fun (u, i) => Sum.elim (seed ω H u) (A.pk ω H u) i)
      fun (s, i) => Sum.elim (A.ct ω H s) (A.preKeys ω H real κ s) i⟩

theorem innerMean_avg {Z : Type} (real : Prop) (f : Z → InnerView P K U S → ℚ) :
    A.innerMean real (fun x => avg fun z => f z x) = avg fun z => A.innerMean real (f z) := by
  simp only [innerMean, avg_comm (β := Z)]

theorem innerMean_run (M : InnerAttacker lm K P.withLongTag.Ciphertext (P.withLongTag.InnerInput U S))
    (real : Prop) : (A.innerMean real fun x => ind (M.run x.H x.oracle x.seen (fun _ => []) = 1)) =
    P.withLongTag.innerGameProb A.φ A.dest A.who M real := by
  simp only [innerMean, avg_prod]
  rfl

/-- Challenge `s`, as an inner attacker prepares it: the relabelled ciphertext and its shared key. -/
def prepared (x : InnerView P K U S) (s : Fin S) : (pad P p).withLongTag.Ciphertext ⊕ Fin keyBits → Bit :=
  let seed i := x.seen (inl (A.dest s, inl i))
  let pk i := x.seen (inl (A.dest s, inr i))
  let ct := appendZeros p fun i => x.seen (inr (s, inl i))
  Sum.elim ((A.dig G).relabel seed pk ct)
    ((pad P p).withLongTag.sharedKey (A.dig G) x.H seed pk (fun i => x.seen (inr (s, inr i))) ct)

/-- The indicator that `E` accepts when an inner attacker runs her on these challenges. -/
def simulated (x : InnerView P K U S)
    (challenges : Fin S × ((pad P p).withLongTag.Ciphertext ⊕ Fin keyBits) → Bit) : ℚ :=
  let oracle k := decapsFromInner (A.dig G) x.H (fun i => x.seen (inl (A.who k, inl i)))
    (fun i => x.seen (inl (A.who k, inr i))) (z (A.who k)) (beforeZeros P p) (zeroPosition P) (x.oracle k)
  ind (A.E.run x.H G oracle (Sum.elim (Sum.elim (x.seen ∘ inl) challenges) fun q => z q.1 q.2)
    (fun _ => []) () = 1)

/-- The probability of that, over the long hash, for the challenges that it prepares. -/
def simulation (x : InnerView P K U S) : ℚ :=
  avg fun G => A.simulated z G x fun q => A.prepared G x q.1 q.2

theorem innerMean_simulation (real : Prop) : A.innerMean real (A.simulation z) = A.hashedGame z real :=
  A.innerMean_avg real _

section
variable [Fintype B] (longQuery : 2 * Nat.card B + 2 ^ 12 ≤ h')
  (digest : (pad P p).withLongTag.OracleDigestCost (fun _ G => G) A.dig h' e)
  (price : d' + (p * 2 + 1) + 320 + (e + h) ≤ d)
include longQuery digest price

/-- The simulation is a program: it prepares the `S` challenges, and then runs `E`. -/
theorem attains_simulation {Λ : (InnerView P K U S → ℚ) → ℚ} (linear : CommutesWithMeans Λ) :
    Attains Λ (·.H) (·.oracle) h d' (A.E.cost h h' d + S * (e + h)) (vec (·.seen)) (fun _ _ => [])
      (A.simulation z) := by
  have seen (i) : Has (vec fun x : InnerView P K U S => x.seen) fun x => x.seen i := .inl ⟨i, rfl⟩
  have prepare := supplies_all (Λ := Λ) (H := (·.H)) (D := (·.oracle)) (h := h) (d := d')
    (val := fun x G => A.prepared G x) (List.finRange S) (vec (·.seen)) (fun _ _ _ => 0)
    (fun s V old => Supplies.sent_and_sharedKey linear longQuery digest
      (seed := fun x i => x.seen (inl (A.dest s, inl i))) (pk := fun x i => x.seen (inl (A.dest s, inr i)))
      (k := fun x i => x.seen (inr (s, inr i))) (ct := fun x => appendZeros p fun i => x.seen (inr (s, inl i)))
      (fun _ => old (seen _)) (fun _ => old (seen _)) (fun _ => old (seen _))
      (hasV_appendZeros fun i => old (seen (inr (s, inl i)))))
    fun _ _ => .const 0
  simp only [List.mem_finRange, ite_true, List.length_finRange] at prepare
  refine prepare (fun _ _ => []) (fun _ _ _ => 0) (fun x G => A.simulated z G x) _ (fun _ _ _ => rfl)
    fun V m tb challenges old ready table others => ?_
  exact attains_attacker_run linear longQuery digest (beforeZeros P p) (zeroPosition P)
    (fun k => z (A.who k)) price A.E (μ := fun _ _ => [])
    (seed := fun x k i => x.seen (inl (A.who k, inl i))) (pk := fun x k i => x.seen (inl (A.who k, inr i)))
    (s := fun x => Sum.elim (Sum.elim (x.seen ∘ inl) (challenges x)) fun q => z q.1 q.2)
    (fun | inl (inl i) => old (seen (inl i)) | inl (inr q) => ready q | inr _ => .const _)
    (fun _ _ => old (seen _)) (fun _ _ => old (seen _)) (fun x _ _ => others x _ (by simp)) table

/-- **She cannot tell real from uniform pre-keys** better than an attacker in the inner game can. -/
theorem near_hashedGame {ε : ℚ} (secure : ∀ M, InnerAttacker.cost h d' M ≤ A.E.cost h h' d + S * (e + h) + 4 →
    |P.withLongTag.innerGameProb A.φ A.dest A.who M True - P.withLongTag.innerGameProb A.φ A.dest A.who M False| ≤ ε) :
    Near (A.hashedGame z True) (A.hashedGame z False) ε := by
  have attacker (r r' : Prop) : ∃ M, InnerAttacker.cost h d' M ≤ A.E.cost h h' d + S * (e + h) + 4 ∧
      A.hashedGame z r - A.hashedGame z r' ≤
        P.withLongTag.innerGameProb A.φ A.dest A.who M r - P.withLongTag.innerGameProb A.φ A.dest A.who M r' := by
    have linear : CommutesWithMeans fun f => A.innerMean r f - A.innerMean r' f := fun f => by
      simp only [innerMean_avg, avg_sub]
    simpa only [innerMean_simulation, innerMean_run] using
      (A.attains_simulation z longQuery digest price linear).exists_attacker
  obtain ⟨M, cost, better⟩ := attacker True False
  obtain ⟨M', cost', better'⟩ := attacker False True
  exact ⟨better.trans (abs_sub_le_iff.1 (secure M cost)).1,
    better'.trans (abs_sub_le_iff.1 (secure M' cost')).2⟩

end

/-! ## Uniform pre-keys against uniform keys -/

/-- Keys, ciphertexts and the inner oracles do not use the final hash. -/
theorem surroundings_congr (fits : CountersFit P.withLongTag) (hn : n + 1 < 2 ^ 56) (H' : Hash lm)
    (agree : AgreeBeforeFinalHash H H') : A.surroundings z G ω H' = A.surroundings z G ω H := by
  obtain ⟨matrix, randomness, encrypt, decrypt⟩ :=
    scheme_eq_of_hash_agree fits fun use j a v w _ => agree use j a v w (by omega)
  have expand : hashStream H' 4 (n + 1) = hashStream H 4 (n + 1) :=
    funext₃ fun _ _ j => agree 4 _ _ _ _ (by decide) (j.2.trans hn)
  have seeds : seed ω H' = seed ω H :=
    funext fun u => congrArg first40 (congrFun₃ expand (ω.1 u) (zeroPad (ω.2.1 u)) 0)
  have secrets : A.sk ω H' = A.sk ω H := by unfold sk; rw [expand]
  have keys : A.pk ω H' = A.pk ω H := by unfold pk; rw [matrix, seeds, secrets]
  have ciphertexts : A.ct ω H' = A.ct ω H := by unfold ct coins; rw [encrypt, randomness, seeds, keys]
  have oracles : A.innerOracle ω H' = A.innerOracle ω H := by
    unfold innerOracle; rw [ciphertexts, decrypt, seeds, secrets]
  unfold surroundings
  rw [seeds, keys, ciphertexts, oracles]

omit [KeyLength] in
/-- The bound of `near_fresh_keys` for `t` guesses, on average over the salts. -/
theorem mean_over_salts_le {t : ℚ} (ht : 0 ≤ t) :
    (avg fun ω : SeedsAndMessages lm U S => (Nat.card Bytes40 : ℚ)⁻¹ * (S * S) +
      t * ((1 + S * ind (¬ ∀ s s', ω.2.2 s ∘ inl = ω.2.2 s' ∘ inl → s = s')) *
        (Nat.card Bytes40 : ℚ)⁻¹)) ≤
    (S * S + t * (1 + S * (S * S) / 2 ^ 256)) / 2 ^ 320 := by
  have salts : (avg fun ω : SeedsAndMessages lm U S =>
      ind (¬ ∀ s s', ω.2.2 s ∘ inl = ω.2.2 s' ∘ inl → s = s')) ≤ (2 ^ 256)⁻¹ * (S * S) := by
    rw [← cast_card_bits]
    refine (avg_prod _).trans_le (avg_le_const fun _ => (avg_prod _).trans_le (avg_le_const fun _ => ?_))
    exact Pr_collision_le (S := S)
      (unif_restrict (X := Bit) (e := (inl : Fin 256 → SaltAndMessage lm)) fun _ _ => inl.inj)
  rw [avg_add, avg_const, avg_mul, avg_mul', avg_add, avg_const, avg_mul,
    show (Nat.card Bytes40 : ℚ) = 2 ^ 320 from cast_card_bits 320]
  linear_combination (t * S / 2 ^ 320) * salts

/-- **She cannot tell hashes of uniform pre-keys from uniform keys**, unless two pre-keys collide or she
guesses one. -/
theorem near_freshGame [Finite B] (fits : CountersFit P.withLongTag) (hn : n + 1 < 2 ^ 56) (query : 0 < h)
    (price : h ≤ d) (cost : A.E.cost h h' d ≤ T) :
    Near (A.hashedGame z False) (A.freshGame z)
      ((S * S + T / h * (1 + S * (S * S) / 2 ^ 256)) / 2 ^ 320) := by
  have near (G) (ω : SeedsAndMessages lm U S) :=
    near_fresh_keys G (fun s => ω.2.2 s ∘ inl) A.E (A.surroundings z G ω)
      (fun H => A.surroundings_congr z G ω H fits hn) query price cost
  unfold hashedGame freshGame accepts derivedKeys preKeys
  simp only [ite_false]
  exact near_const fun G => (near_avg (near G)).le (mean_over_salts_le (by positivity))

end FixedAttack

/-- **If the pre-keys look uniform, so do the shared keys.** The inner attacker costs `e + h` more for each
challenge. The last term is for two equal pre-keys, and for guessing one. -/
theorem _root_.ShannonKEM.Transform.ccaSecure_of_innerSecure [Finite P.Ct] {φ : (Fin n → Block) → P.Sk}
    {bound : ℕ → ℕ → ℕ → ℕ → ℚ} (fits : CountersFit P.withLongTag) (hn : n + 1 < 2 ^ 56)
    (secure : P.withLongTag.InnerSecure φ bound) :
    (pad P p).withLongTag.CcaSecure φ fun U S T h e => bound U S (T + S * (e + h) + 4) h +
      (S * S + (T + 4 : ℕ) / h * (1 + S * (S * S) / 2 ^ 256)) / 2 ^ 320 := by
  intro B _ dig U S dest K who h h' c e d T E query longQuery encryption digest charge cost _
  let A : FixedAttack P p n U S B K := ⟨φ, dig, dest, who, E⟩
  have length : Nat.card (pad P p).withLongTag.Ct = Nat.card P.withLongTag.Ct + p := by
    show Nat.card (Fin 1088 ⊕ P.Ct ⊕ Fin p) = Nat.card (Fin 1088 ⊕ P.Ct) + p
    simp only [Nat.card_sum, Nat.card_fin, Nat.add_assoc]
  have cost : A.E.cost h h' d ≤ T := cost
  -- From real pre-keys to uniform ones, and from their hashes to uniform keys.
  have preKeys := near_const fun z =>
    A.near_hashedGame (h := h) (d := d) (d' := c + 1 + 2 * Nat.card P.withLongTag.Ct + h) z longQuery digest
      (by omega) fun M cheap => secure U S dest K who h _ (T + S * (e + h) + 4) M query
        (fun _ => charged_of_encryptionCost_pad encryption) (by omega)
  have keys := near_const fun z =>
    A.near_freshGame z fits hn (by omega) (by omega) (cost.trans (Nat.le_add_right T 4))
  show |A.givenGame True - A.givenGame False| ≤ _
  rw [A.givenGame_true, A.givenGame_false]
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le_iff.2 preKeys) (abs_sub_le_iff.2 keys))

end ShannonKEM.Transform.Cca
