import ShannonKEM.ClassicalSecurity.ManyCiphertexts.QueriesBySalt
import ShannonKEM.GeneralForm.Encryption
import ShannonKEM.Specification.Sampler.FirstPassingDraw
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.SimulatorCost
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.LongTag
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.SaltTest
/-!
# Showing the attacker a matrix of the solver's choice

The solver has matrices, but a public key has a seed. So the solver programs the hash function to expand
the seed to its matrix (`programMatrix`). If that matrix is uniform, the hash function stays uniform.

A ciphertext also has two parts that do not involve the sender's vectors: the end of the tag, and the
bits that fill up the last byte. The solver draws these first (`avg_split_coins`).

With this the attacker becomes a test on matrices (`hitTestOf`, `saltCountOf`). On real matrices she
sees exactly the keys and ciphertexts of the scheme (`publicKey_eq_pub`, `encrypt_eq_enc`).
-/
noncomputable section
namespace ShannonKEM.Scheme
open Classical Sum Basic Transform
open Function (extend)
variable (R : Parameters) {K : Type} {U S h d T J : ℕ}

/-- The dimensions of the matrices of a parameter set. -/
abbrev Parameters.shape : Shape := ⟨R.k1, R.k2, R.ta, R.tb, R.la, R.lb, 0, R.lm⟩

/-- A uniform table is a uniform string whose positions are pairs. -/
theorem unif_ofPairs {α β : Type} : Unif fun (y : α × β → Bit) i j => y (i, j) :=
  avg_inv _ (fun (y : Table α β) p => y p.1 p.2) (fun _ => rfl) fun _ => rfl

/-! ## The fill byte

The sender's vectors are sampled from the first `64 ℓ_B t` bits of the coins, and the next byte gives
the bits that fill up the ciphertext. -/

/-- The coins `c`, with `y` as their fill byte. -/
def withFillByte {J : ℕ} (y : Fin 8 → Bit) (c : Fin J → Block) : Fin J → Block := fun j b =>
  if h : 64 * (R.lb * R.tb) ≤ j.1 * 1088 + b.1 ∧ j.1 * 1088 + b.1 < 64 * (R.lb * R.tb) + 8
  then y ⟨j.1 * 1088 + b.1 - 64 * (R.lb * R.tb), by omega⟩ else c j b

/-- The bits for the sender's vectors stay as they are. -/
theorem flat_withFillByte {J : ℕ} (y) (c : Fin J → Block) {p : ℕ} (h : p < 64 * (R.lb * R.tb)) :
    flat (withFillByte R y c) p = flat c p := by
  unfold flat
  split
  · exact dite_eq_right (by (try dsimp only); omega)
  · rfl

/-- The filling depends only on the fill byte. -/
theorem fillBits_withFillByte (y) (c c' : Fin J → Block) :
    R.fillBits (withFillByte R y c) = R.fillBits (withFillByte R y c') := by
  funext i
  have := i.2
  have : R.fillLength < 8 := Nat.mod_lt _ (by decide)
  unfold Parameters.fillBits flat
  split
  · rw [withFillByte, withFillByte, dite_eq_left (by dsimp only; omega), dite_eq_left (by dsimp only; omega)]
  · rfl

/-- Uniform coins with a new uniform fill byte are uniform. -/
theorem unif_withFillByte : Unif fun p : (Fin 8 → Bit) × (Fin J → Block) => withFillByte R p.1 p.2 := by
  intro f
  -- The positions of the fill byte among the coins, and their offsets in the byte.
  let Fill := {p : Fin J × Fin 1088 //
    64 * (R.lb * R.tb) ≤ p.1.1 * 1088 + p.2.1 ∧ p.1.1 * 1088 + p.2.1 < 64 * (R.lb * R.tb) + 8}
  let offset (p : Fill) : Fin 8 :=
    ⟨p.1.1.1 * 1088 + p.1.2.1 - 64 * (R.lb * R.tb), by have := p.2; omega⟩
  have distinct (p q) (equal : offset p = offset q) : p = q := by
    have := p.2
    have := q.2
    have := Fin.mk.inj equal
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rw [← unif_ofPairs f, avg_extend (e := (Subtype.val : Fill → _)) fun _ _ => Subtype.ext, avg_prod,
    avg_comm, ← unif_ofPairs]
  refine avg_congr fun x => Eq.trans ?_
    (unif_restrict distinct fun z => f fun i j => extend (Subtype.val : Fill → _) z x (i, j))
  refine avg_congr fun y => congrArg f (funext₂ fun j b => ?_)
  dsimp only [withFillByte]
  split
  · next inside =>
    exact (extend_on (e := (Subtype.val : Fill → _)) (fun _ _ => Subtype.ext) x
      (fun p => y (offset p)) ⟨(j, b), inside⟩).symm
  · next outside =>
    exact (extend_off (fun p equal => outside (by have := p.2; rwa [equal] at this)) _ _).symm

variable [Coding]

instance : Fintype R.encryption.Sk := inferInstanceAs (Fintype (Fin _ → Block))
instance : Nonempty R.encryption.Sk := inferInstanceAs (Nonempty (Fin _ → Block))
instance : Fintype R.encryption.Ct := inferInstanceAs (Fintype (_ × _ ⊕ _))

/-- Of the coins `c` of the challenges, the end of the tag and the fill byte can be drawn first, as `x`.
The other variables stand for the secret keys `a`, the salts `b` and the messages `m`. -/
theorem avg_split_coins {α β γ : Type}
    (f : α → β → γ → (Fin S → Fin (R.encryption.coinBlocks + 1) → Block) → ℚ) :
    (avg fun a => avg fun b => avg fun m => avg fun c => f a b m c) =
      avg fun b => avg fun x : Fin S → Fin 1088 ⊕ Fin 8 → Bit => avg fun a => avg fun m =>
        avg fun c : Fin S → Fin R.encryption.coinBlocks → Block =>
          f a b m fun s => Matrix.vecCons (x s ∘ inl) (withFillByte R (x s ∘ inr) (c s)) := by
  have coins (g : (Fin S → Fin (R.encryption.coinBlocks + 1) → Block) → ℚ) :
      avg g = avg fun x : Fin S → Fin 1088 ⊕ Fin 8 → Bit =>
        avg fun c : Fin S → Fin R.encryption.coinBlocks → Block =>
          g fun s => Matrix.vecCons (x s ∘ inl) (withFillByte R (x s ∘ inr) (c s)) := by
    rw [← avg_inv (fun (p : (Fin S → Block) × (Fin S → Fin 8 → Bit)) s => Sum.elim (p.1 s) (p.2 s))
      (fun w => (fun s => w s ∘ inl, fun s => w s ∘ inr)) (fun _ => rfl)
      (fun w => funext fun s => Sum.elim_comp_inl_inr (w s)), avg_prod, avg_firstBlocks g]
    exact avg_congr fun x =>
      ((unif_withFillByte R).pi fun c => g fun s => Matrix.vecCons (x s) (c s)).symm.trans (avg_zip _)
  refine (avg_comm _).trans (avg_congr fun b => ?_)
  exact (avg_congr fun a => (avg_congr fun m => coins _).trans (avg_comm _)).trans (avg_comm _)

/-- A ciphertext after its salt and the first 96 bytes of its tag. It has the components `ct`, and `τ`
holds the end of the tag and the fill byte. -/
def ciphertextBody (τ : Fin 1088 ⊕ Fin 8 → Bit) (ct : Fin R.lb × (Fin R.k2 ⊕ Fin R.la) → Bit) :
    R.encryption.withLongTag.Ct → Bit :=
  Sum.elim (τ ∘ inl)
    (Sum.elim ct (R.fillBits (withFillByte R (J := R.encryption.coinBlocks) (τ ∘ inr) fun _ _ => 0)))

/-! ## Programming the matrix -/

/-- Block `b` of stream `c` has the number `c + 2^32 b`. These numbers differ and fit into seven bytes. -/
theorem countersFit (sizes : R.k1 + R.slots ≤ 2 ^ 32 ∧ R.k2 + R.la ≤ 2 ^ 32 ∧ R.maskBlocks < 2 ^ 56 ∧
      R.lb * R.tb / 17 + 1 + 1 + 1 < 2 ^ 56)
    (chain : 0 < R.chainLength ∧ R.chainLength < 2 ^ 56) : CountersFit R.encryption.withLongTag := by
  refine ⟨⟨fun i => ?_, fun i j equal => ?_⟩, sizes.2.2, chain⟩
  · have := (rp i).1.2
    have := (rp i).2.2
    show (rp i).1.1 + 2 ^ 32 * (rp i).2.1 < _
    omega
  · have := (rp i).1.2
    have := (rp j).1.2
    replace equal : (rp i).1.1 + 2 ^ 32 * (rp i).2.1 = (rp j).1.1 + 2 ^ 32 * (rp j).2.1 := equal
    have pairs : rp i = rp j := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact finProdFinEquiv.symm.injective pairs

/-- The stream of an entry of the matrix, and its position in that stream. -/
def inStream (p : Fin R.k2 × Fin R.k1) : Fin R.k1 × Fin ((R.k2 + R.la + 1087) / 1088 * 1088) :=
  (p.2, ⟨p.1, by omega⟩)

omit [Coding] in
theorem pr_inStream (p) : (pr (inStream R p)).1 = p.2 * ((R.k2 + R.la + 1087) / 1088 * 1088) + p.1 :=
  pr_val ..

/-- The block and the bit, among those hashed from the seed, that hold an entry of the matrix. -/
def entryPosition (p : Fin R.k2 × Fin R.k1) : Fin R.encryption.matrixBlocks × Fin 1088 :=
  rp ⟨p.2 * ((R.k2 + R.la + 1087) / 1088 * 1088) + p.1,
    ((pr_inStream R p).symm.trans_lt (Fin.is_lt _)).trans_le
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans_eq (Nat.mul_assoc ..).symm)⟩

theorem entryPosition_inj (p q) (equal : entryPosition R p = entryPosition R q) : p = q := by
  have numbers := congrArg Fin.val (finProdFinEquiv.symm.injective equal)
  obtain ⟨columns, rows⟩ := Prod.mk.inj <| finProdFinEquiv.injective (a₁ := inStream R p)
    (a₂ := inStream R q) (Fin.ext ((pr_inStream R p).trans (numbers.trans (pr_inStream R q).symm)))
  exact Prod.ext (Fin.ext (Fin.mk.inj rows)) columns

/-- The blocks `pad` for a seed, overwritten so that they give the matrix `A`. -/
def programMatrix (pad : Fin R.encryption.matrixBlocks × Fin 1088 → Bit) (A : Table (Fin R.k2) (Fin R.k1)) :
    Fin R.encryption.matrixBlocks → Block :=
  fun j i => extend (entryPosition R) (fun p => A p.1 p.2) pad (j, i)

theorem A_programMatrix (pad A) : R.A (programMatrix R pad A) = A := funext₂ fun r c =>
  (dite_eq_left ⟨(entryPosition R (r, c)).1.2, (entryPosition R (r, c)).2.2⟩).trans
    (extend_on (entryPosition_inj R) pad _ (r, c))

/-- The slot strings come after the matrix, so the encoding of a message does not depend on `A`. -/
theorem encode_programMatrix (pad A g μ) :
    R.encode (programMatrix R pad A) g μ = R.encode (fun j i => pad (j, i)) g μ := by
  refine funext₂ fun j r => congrArg (· + _) ?_
  unfold Parameters.slotString flat
  split
  · refine extend_off (fun p equal => ?_) _ _
    have numbers := (congrArg Fin.val ((pr_rp _).symm.trans (congrArg pr equal))).trans (pr_val ..)
    have inMatrix := (pr_inStream R p).symm.trans_lt (Fin.is_lt _)
    simp only [Nat.div_add_mod', Nat.add_mul R.k1] at numbers inMatrix
    omega
  · rfl

/-- Uniform blocks that are programmed with a uniform matrix are uniform. -/
theorem unif_programMatrix : Unif fun p : _ × _ => programMatrix R p.2 p.1 := by
  intro f
  rw [← unif_ofPairs f, avg_extend (entryPosition_inj R), avg_prod, avg_comm]
  exact avg_congr fun pad => (unif_ofPairs _).symm

/-! ## The attacker as a test

We fix the seeds, the pre-keys `κ`, the starts `t` of the tags, the salts `σ`, and the ends of the tags
with the fill bytes `τ`. The pair `θ` holds the blocks hashed from the seeds, before they are programmed,
and those hashed from the tags. All these blocks have `distinct` hash inputs. -/

section
variable (dest : Fin S → Fin U) (who : K → Fin U)
  (E : InnerAttacker R.lm K R.encryption.withLongTag.Ciphertext (R.encryption.withLongTag.InnerInput U S))
  (shortMessage : R.lm ≤ 320) (hashCost : 2 ^ 14 ≤ h) (charged : K → R.encryption.withLongTag.Charged h d)
  (totalCost : E.cost h d ≤ T) (counters : CountersFit R.encryption.withLongTag)
  {q : ℚ} (hq : (1 : ℚ) / R.chainLength + R.chainLength / 2 ^ 207 ≤ q)
  (seed : Fin U → Bytes40) (κ : Fin S → Bytes40) (t : Fin S → Fin 768 → Bit)
  (distinct : ∀ p q, programmedInput R.encryption.withLongTag seed t p = programmedInput R.encryption.withLongTag seed t q → p = q)
  (σ : Fin S → Fin 256 → Bit) (τ : Fin S → Fin 1088 ⊕ Fin 8 → Bit)
  (θ : (Fin U → Fin R.encryption.matrixBlocks × Fin 1088 → Bit) ×
    (Fin S → Fin R.encryption.maskBlocks → Block))

/-- `observesOnKeys`, for the keys `N` and the ciphertexts `ct` given as matrices. The hash function is
`H`, programmed with the matrices of these keys. -/
def observesOnMatrices (N : Fin U → KeyMatrix R.shape) (ct : Fin S → CiphertextMatrix R.shape) (H : Hash R.lm) :=
  observesOnKeys R.encryption.withLongTag who E seed κ (fun s => Sum.elim (σ s) (t s))
    (extend (programmedInput R.encryption.withLongTag seed t)
      (Sum.elim (fun p => programMatrix R (θ.1 p.1) (N p.1 ∘ inl) p.2) fun p => θ.2 p.1 p.2) H)
    (fun u p => N u (inr p.1) p.2) fun s => ciphertextBody R (τ s) fun p => ct s p.1 p.2

/-- The programmed inputs belong neither to the sender's randomness nor to a chain. -/
theorem programmed_outside_chains (i) :
    ¬ HasUse 5 (programmedInput R.encryption.withLongTag seed t i) ∧ ¬ HasUse 6 (programmedInput R.encryption.withLongTag seed t i) := by
  have other (use : ℕ) (small : use < 5) {j a} {w : SaltAndMessage R.lm → Bit} :
      ¬ HasUse 5 (hashInput use j a (fun _ => 0) w) ∧ ¬ HasUse 6 (hashInput use j a (fun _ => 0) w) := by
    rw [hasUse_hashInput (by omega), hasUse_hashInput (by omega)]
    omega
  cases i
  exacts [other 1 (by decide), other 2 (by decide)]

include shortMessage hashCost charged totalCost distinct in
/-- The solver can run the attacker on matrices, and accept if she hits one of the `watched` points `w s`
or gives an output in `o`. Beyond her own cost, it pays for storing the programmed blocks, for the chains
of the `S` points, and for computing the ciphertexts. -/
theorem solverCanRun_observes (watched : Fin S → Prop) (w : Fin S → Bytes40 × (SaltAndMessage R.lm → Bit))
    (o) :
    SolverCanRun DecodingIsHard R.shape U S
      (T + (U * R.encryption.matrixBlocks + S * R.encryption.maskBlocks) * 2306 +
        S * (R.chainLength * 2306 + 1162) + S * (R.lb * (R.k2 + R.la)) * (R.tb + 1) + 3)
      fun N ct => Pr fun H => observesOnMatrices R who E seed κ t σ τ θ N ct H
        (fun q => ∃ s, watched s ∧ EndsChain (w s) q) NoEvent NoEvent o := by
  intro _ _ _ _ _ someBit hard N ct hasKeys bitCost
  have ciphertexts := Cost.vec
    (v := fun x (p : Fin S × Fin R.lb × Basic.Row R.shape) => ct x p.1 p.2.1 p.2.2)
    fun p => bitCost p.1 p.2.1 p.2.2
  have simulator := simulate_attacker (n := R.chainLength) (Pk := R.encryption.Pk) someBit shortMessage hashCost E totalCost
    (fun k => streamLabel 5 0 (seed (who k)))
    (fun x H k μ => R.encryption.withLongTag.encryptWith H (seed (who k))
      (fun p => N x (who k) (inr p.1) p.2) (R.encryption.withLongTag.directCoins H (seed (who k)) μ) μ)
    watched w o _ distinct (programmed_outside_chains R seed t)
    (fun x => Sum.elim (fun p => programMatrix R (θ.1 p.1) (N x p.1 ∘ inl) p.2) fun p => θ.2 p.1 p.2)
    (fun x => innerInput R.encryption.withLongTag seed κ (fun s => Sum.elim (σ s) (t s))
      (fun u p => N x u (inr p.1) p.2) fun s => ciphertextBody R (τ s) fun p => ct x s p.1 p.2)
    (ciphertexts.bind (m := 0) fun V old new => .done fun _ wanted =>
      wanted.elim (HasV.vec ?input _) (HasM.ent ?programmed _)) ?decapsulation
  case input =>
    -- Her input consists of constants, and of bits of the keys and the ciphertexts.
    rintro (⟨u, i | p⟩ | ⟨s, (i | i | p | i) | i⟩)
    exacts [.const _, old (hasKeys u _ _), .const _, .const _, hasV new (s, p), .const _, .const _]
  case programmed =>
    -- The programmed blocks consist of constants, and of bits of the keys.
    rintro (p | p) i
    · simp only [Sum.elim_inl, programMatrix, extend]
      split
      exacts [old (hasKeys _ _ _), .const _]
    · exact .const _
  case decapsulation =>
    -- The circuit that she is charged for answers her decapsulation queries.
    intro k
    obtain ⟨M, cheap, answers⟩ := charged k
    refine ⟨M, seed (who k), fun p => inl (who k, inr p), cheap, fun x H entry z => ?_⟩
    obtain ⟨-, -, encrypt_eq, -, coins_eq, -⟩ := direct_scheme_unchained R.encryption.withLongTag H
    refine Eq.trans ?_ ((replyFromEntry_readStored (H := H) R.encryption.withLongTag entry (seed (who k))
      (fun p => N x (who k) (inr p.1) p.2) z).trans (congrArg (fun y => replyFromEntry _ (y = z)) (answers ..).symm))
    rw [← encrypt_eq, ← coins_eq]
    rfl
  simp only [Nat.card_prod, Nat.card_sum, Nat.card_fin, Nat.add_zero] at simulator
  exact ⟨_, inferInstance, inferInstance, _, simulator.decodingIsHardGiven hard, fun x => rfl⟩

/-- The attacker, as a test whose hits the solver watches. -/
def hitTestOf : HitTest DecodingIsHard R.shape U S
    (T + 1 + (U * R.encryption.matrixBlocks + S * R.encryption.maskBlocks) * 2306 +
      S * (R.chainLength * 2306 + 1162) + S * (R.lb * (R.k2 + R.la)) * (R.tb + 1) + 3) where
  hitChance m watched N ct := Transform.programmedHitProb R.encryption.withLongTag dest who E seed κ t σ m watched
    (fun u => programMatrix R (θ.1 u) (N u ∘ inl)) θ.2 (fun u p => N u (inr p.1) p.2)
    fun s => ciphertextBody R (τ s) fun p => ct s p.1 p.2
  nonneg _ _ _ _ := avg_nonneg fun _ => ind_nonneg _
  le_sum m watched part used covers N ct := by
    simp only [Transform.programmedHitProb, Pr, ← avg_mul, ← ind_and]
    rw [← avg_sum]
    refine avg_le fun H => (ind_le fun someHit => ?_).trans (ind_exists_le_sum _)
    exact runReaches_exists (q := fun i q => ∃ s, part i s ∧ EndsChain (seed (dest s), Sum.elim (σ s) (m s)) q)
      (ok := used) (fun _ ⟨s, isWatched, isHit⟩ => (covers s isWatched).imp fun _ z => ⟨z.1, s, z.2, isHit⟩)
      E _ _ _ someHit
  canRun m watched := solverCanRun_observes R who E shortMessage hashCost charged (Nat.le_succ_of_le totalCost) seed κ t
    distinct σ τ θ watched (fun s => (seed (dest s), Sum.elim (σ s) (m s))) NoEvent

/-- The salts of her `T / h` hash queries. A query carries the salt of at most one challenge, unless two
salts collide. -/
def saltCountOf : SaltCount (hitTestOf R dest who E shortMessage hashCost charged totalCost seed κ t distinct σ τ θ) (T / h)
    (1 + S * ind (¬ ∀ s s', σ s = σ s' → s = s')) q where
  carries i s N ct := Pr fun H =>
    observesOnMatrices R who (saltTest (σ s) E i) seed κ t σ τ θ N ct H NoEvent NoEvent NoEvent (· = 1)
  bounded _ _ _ _ := avg_01 fun _ => ind_01 _
  guess m N ct s := by
    refine le_of_eq_of_le ?_ (avg_hit_le_saltTests counters hq (by omega) who E totalCost seed κ _ _ _
      (programmed_outside_chains R seed t) _ (seed (dest s)) (σ s))
    simp only [hitTestOf, Transform.programmedHitProb, exists_eq_left, Function.update_self]
  total i N ct := (avg_sum _).symm.trans_le <| avg_le_const fun H =>
    sum_ind_le_of_same_salt σ _ fun _ _ => saltTest_unique E _ _ _ _
  canRun i s := by
    -- Run the salt test, watch for no hit, and accept if its output is not 1.
    have negated := solverCanRun_observes R who (saltTest (σ s) E i) shortMessage hashCost charged
      ((saltTest_cost (by omega) _ E i).trans (Nat.succ_le_succ totalCost)) seed κ t distinct σ τ θ NoEvent
      (fun _ => (fun _ => 0, fun _ => 0)) (· ≠ 1)
    refine (congrArg _ (funext₂ fun N ct => ?_)).mp negated
    exact (avg_congr fun H => (ind_congr (outputs_other_iff (fun _ ⟨_, never, _⟩ => never) _ _ _ _)).trans
      (ind_not _)).trans ((avg_sub ..).trans (congrArg (· - _) (avg_const _)))

end

/-! ## Real matrices give the keys and ciphertexts of the scheme -/

/-- `wb` gives the sender's vectors, as vectors of the right weight, whatever the fill byte is. They take
each value with at least 1000/1001 times its probability under the uniform distribution. -/
def SamplesSender (wb : (Fin R.encryption.coinBlocks → Block) → Noise R.shape) : Prop :=
  (∀ y x, R.senderVectors (withFillByte R y x) = fun i => (wb x i).1) ∧
    ∀ f : _ → ℚ, (∀ b, 0 ≤ f b) → avg f ≤ 1001 / 1000 * avg fun a => f (wb a)

attribute [local irreducible] avg
variable {R} {wa : R.encryption.Sk → Secret R.shape}
  {wb : (Fin R.encryption.coinBlocks → Block) → Noise R.shape}
  (keyVectors_eq : ∀ x : R.encryption.Sk, R.keyVectors x = fun i => (wa x i).1) (sender : SamplesSender R wb)
include keyVectors_eq sender

/-- The public key consists of the last rows of `Â`. -/
theorem publicKey_eq_pub (x sk) :
    R.encryption.publicKey x sk = fun p => pub (P := R.shape) (R.A x) (wa sk) (inr p.1) p.2 :=
  funext fun p => congrArg (fun e : Table (Fin R.la) (Fin R.k1 ⊕ Fin R.k2) =>
    e p.1 (inl p.2) + (fun r => R.A x r p.2) ⬝ᵥ (e p.1 ∘ inr)) (keyVectors_eq sk)

/-- A ciphertext consists of the syndromes under `Â` plus the encoded message, and of the filling. -/
theorem encrypt_eq_enc (x sk g y c μ) :
    R.encryption.encrypt x (R.encryption.publicKey x sk) g (withFillByte R y c) μ =
      Sum.elim (fun p => enc (P := R.shape) (pub (R.A x) (wa sk)) (wb c) (R.encode x g μ) p.1 p.2)
        (R.fillBits (withFillByte R (J := R.encryption.coinBlocks) y fun _ _ => 0)) := by
  rw [publicKey_eq_pub keyVectors_eq sender]
  refine congr (congrArg Sum.elim (funext fun p => ?_)) (fillBits_withFillByte ..)
  exact congrArg (fun f : Table (Fin R.lb) (Fin R.k2 ⊕ Fin R.k1) =>
    Sum.elim (f p.1 ∘ inl) (fun _ => 0) p.2 + R.encode x g μ p.1 p.2 +
      pub (P := R.shape) (R.A x) (wa sk) p.2 ⬝ᵥ (f p.1 ∘ inr)) (sender.1 y c)

end ShannonKEM.Scheme
