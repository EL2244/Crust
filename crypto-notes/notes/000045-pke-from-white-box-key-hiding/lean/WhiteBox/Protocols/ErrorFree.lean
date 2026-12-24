import WhiteBox.Protocols.Transfer

/-!
# Error-free encryption removes the error of the oblivious transfer (Section 8.1)

The sender draws two strings and transfers one of them bit by bit. Each string serves as the coins for a key pair, under
which he encrypts one of his bits. The receiver checks that her string gives the right public key, and then decrypts. In the
rare case that it does not, she announces her choice and is told the bit.
-/

set_option synthInstance.maxSize 4000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Generator

/-- An encryption scheme that never errs, written in terms of its coins. -/
structure Vault (s : Setting) where
  (r r' pk c : ℕ → ℕ)
  key : ∀ t, Str (r t) → Str (pk t)
  lock : ∀ t, F2 → Str (pk t) × Str (r' t) → Str (c t)
  unlock : ∀ t, Str (r t) → Str (c t) → F2
  sizes : PTime enc r ∧ PTime enc r' ∧ PTime enc pk ∧ PTime enc c
  timeKey : Time (ext enc fun t => Str (r t)) (fun x => key x.1 x.2) s.honest
  timeLock : Time (ext enc fun t => F2 × Str (pk t) × Str (r' t)) (fun x => lock x.1 x.2.1 x.2.2) s.honest
  timeUnlock : Time (ext enc fun t => Str (r t) × Str (c t)) (fun x => unlock x.1 x.2.1 x.2.2) s.honest
  opens : ∀ t μ x ρ, unlock t x (lock t μ (key t x, ρ)) = μ
  hides : ∀ μ, LooksLike s.hostile (fun t => law fun y : Str (r t) × Str (r' t) => (key t y.1, lock t μ (key t y.1, y.2)))
    fun t => law fun y : Str (r t) × Str (r' t) => (key t y.1, lock t 0 (key t y.1, y.2))

theorem exists_vault {s : Setting} {pk sk c : ℕ → ℕ}
    {E : ∀ t, Encryption (Str (pk t)) (Str (sk t)) F2 (Str (c t))} (h : IsEncryption s E) (exact : ∀ t, (E t).Correct 0) :
    Nonempty (Vault s) := by
  have hpk : PTime enc pk := h.sizes.ptime.fst
  have hsk : PTime enc sk := h.sizes.ptime.snd.fst
  have hc : PTime enc c := h.sizes.ptime.snd.snd
  obtain ⟨r, g, hr, hg, gen⟩ := ((Setting.randomized_iff).1 h.gen).common (f := fun t (_ : Unit) => (E t).gen) (by ptime)
  obtain ⟨r', f, hr', hf, encrypts⟩ :=
    ((Setting.randomized_iff).1 h.enc).common (f := fun t => Function.uncurry (E t).enc) (by ptime)
  have hd := Setting.deterministic_iff.1 h.dec
  replace gen (t : ℕ) : (E t).gen = law (g t ()) := gen t ()
  replace encrypts (t : ℕ) (y : Str (pk t)) (μ : F2) : (E t).enc y μ = law (f t (y, μ)) := encrypts t (y, μ)
  replace hg : Time (ext enc fun t => Str (r t)) (fun x => g x.1 () x.2) s.honest :=
    hg.pull (fun x : Σ t, Str (r t) => ⟨⟨x.1, ()⟩, x.2⟩) ((PTree.self.fst.node (PTree.const _)).node PTree.self.snd)
  replace hf : Time (ext enc fun t => F2 × Str (pk t) × Str (r' t)) (fun x => f x.1 (x.2.2.1, x.2.1) x.2.2.2) s.honest :=
    hf.pull (fun x : Σ t, F2 × Str (pk t) × Str (r' t) => ⟨⟨x.1, x.2.2.1, x.2.1⟩, x.2.2.2⟩)
      ((PTree.self.fst.node (PTree.self.snd.snd.fst.node PTree.self.snd.fst)).node PTree.self.snd.snd.snd)
  replace hd : Time (ext enc fun t => Str (sk t) × Str (c t)) (fun x => (E x.1).dec x.2.1 x.2.2) s.honest := hd
  have view (t : ℕ) (μ : F2) : (law fun y : Str (r t) × Str (r' t) => ((g t () y.1).1, f t ((g t () y.1).1, μ) y.2)) =
      (E t).view fun _ => μ := by
    simp only [Encryption.view, gen, encrypts, law_bind, law_map]
    exact law_prod _
  refine ⟨⟨r, r', pk, c, fun t x => (g t () x).1, fun t μ z => f t (z.1, μ) z.2,
    fun t x z => ((E t).dec (g t () x).2 z).getD 0, ⟨hr, hr', hpk, hc⟩, by relative, hf, by relative,
    fun t μ x ρ => ?_, fun μ => ?_⟩⟩
  · by_contra wrong
    have never := exact t μ
    simp only [Encryption.error, gen, encrypts, ex_law, pr_law] at never
    rw [← pr_unif_prod fun y : Str (r t) × Str (r' t) =>
      (E t).dec (g t () y.1).2 (f t ((g t () y.1).1, μ) y.2) ≠ some μ] at never
    exact (pr_unif_pos ⟨(x, ρ), fun right => wrong (by simp only [right, Option.getD_some])⟩).not_ge never
  · simp only [view]
    rcases F2.eq_zero_or_one μ with rfl | rfl
    exacts [.refl _, h.secure.looksLike.symm]

namespace Vault
variable {s : Setting} (K : Vault s) {p : ℕ → Params} (G : ∀ t, Generator (p t)) (m : ℕ → ℕ) (t : ℕ)

/-! ## What is said -/

/-- The coins for a key pair and for one encryption. -/
abbrev Secret : Type := Str (K.r t) × Str (K.r' t)

/-- A public key and a ciphertext. -/
abbrev Box : Type := Str (K.pk t) × Str (K.c t)

/-- Bob's view of what concerns one of his bits: a batch for each coin of the key pair, and the secret. -/
abbrev Side : Type := (Fin (K.r t) → Fin (m t) → (G t).Execution) × K.Secret t

/-- The coins of both parties for the side that Alice has chosen. -/
abbrev Chosen : Type := (Fin (K.r t) → Fin (m t) → (G t).BobCoins × Block (p t)) × K.Secret t

/-- What is said about one side: the batches, each with a masked coin, and the box. -/
abbrev Record : Type := (Fin (K.r t) → (Fin (m t) → (G t).Transcript) × F2) × K.Box t

/-- A message has the exchanges, the boxes, Alice's complaint and Bob's reply. -/
abbrev Talk : Type := (Fin (K.r t) → (G t).Exchange (m t)) × (F2 → K.Box t) × (F2 × F2) × F2

variable {G m} (μ : F2 → F2) (σ : F2)

def box (bit : F2) (y : K.Secret t) : K.Box t := (K.key t y.1, K.lock t bit (K.key t y.1, y.2))

def real (x : K.Chosen G m t) : K.Side G m t := (fun i => (G t).executeAll (x.1 i), x.2)

def record (bit : F2) (x : K.Side G m t) : K.Record G m t :=
  (fun i => ((G t).transcripts (x.1 i), (G t).bobXor (x.1 i) + x.2.1 i), K.box t bit x.2)

/-- The string that Alice receives. -/
def received (v : Fin (K.r t) → Fin (m t) → Block (p t)) (τ : Fin (K.r t) → (G t).Exchange (m t)) : Str (K.r t) :=
  fun i => (τ i σ).2 - (G t).aliceXor (v i) (τ i σ).1

/-- If it does not give the right public key, she says so and names her choice. -/
def complaint (v : Fin (K.r t) → Fin (m t) → Block (p t)) (τ : Fin (K.r t) → (G t).Exchange (m t)) (boxes : F2 → K.Box t) :
    F2 × F2 := if K.key t (K.received t σ v τ) = (boxes σ).1 then 0 else (1, σ)

/-- Message number `n`, given the two records, the complaint and the reply. -/
def message (R : F2 → K.Record G m t) (κ : (F2 × F2) × F2) (n : ℕ) : K.Talk G m t :=
  (fun i => (G t).exchangeUpTo (min n (2 * (p t).L)) fun β => (R β).1 i, fun β => (R β).2,
    if 2 * (p t).L < n then κ.1 else 0, if 2 * (p t).L + 1 < n then κ.2 else 0)

def senderSays (b : F2 → (Fin (K.r t) → Fin (m t) → (G t).BobCoins) × K.Secret t) (n : ℕ) (z : K.Talk G m t) :
    K.Talk G m t :=
  (fun i => if 2 * (p t).L < n then z.1 i else (G t).senderSays (fun β => (b β).2.1 i) (fun β => (b β).1 i) n (z.1 i),
    fun β => K.box t (μ β) (b β).2, if 2 * (p t).L < n then z.2.2.1 else 0,
    if 2 * (p t).L < n then z.2.2.1.1 * μ z.2.2.1.2 else 0)

def receiverSays (a : (Fin (K.r t) → Fin (m t) → Block (p t)) × (Fin (K.r t) → Fin (m t) → Addresses (p t))) (n : ℕ)
    (z : K.Talk G m t) : K.Talk G m t :=
  (fun i => if 2 * (p t).L < n then z.1 i else (G t).receiverSays σ (a.1 i) (a.2 i) n (z.1 i), z.2.1,
    if 2 * (p t).L < n then K.complaint t σ a.1 z.1 z.2.1 else 0, z.2.2.2)

def output (v : Fin (K.r t) → Fin (m t) → Block (p t)) (z : K.Talk G m t) : F2 :=
  if z.2.2.1.1 = 0 then K.unlock t (K.received t σ v z.1) (z.2.1 σ).2 else z.2.2.2

/-! ## The protocol -/

variable (B : Spelling fun t => F2 → (Fin (K.r t) → Fin (m t) → (G t).BobCoins) × K.Secret t)
  (A : Spelling fun t => (Fin (K.r t) → Fin (m t) → Block (p t)) × (Fin (K.r t) → Fin (m t) → Addresses (p t)))
  (M : Spelling fun t => K.Talk G m t)

def transfer : Transfer (B.length t) (A.length t) (M.length t) where
  messages := 2 * (p t).L + 2 + 1
  sender μ b sent := M.write t (K.senderSays t μ (B.read t b) sent.length (M.last t sent))
  receiver σ a sent := M.write t (K.receiverSays t σ (A.read t a) sent.length (M.last t sent))
  output σ a sent := K.output t σ (A.read t a).1 (M.last t sent)

def spell (R : F2 → K.Record G m t) (κ : (F2 × F2) × F2) : Fin (K.transfer t B A M).messages → Str (M.length t) :=
  fun n => M.write t (K.message t R κ n.val)

/-- Bob's coins, from his view of the two sides. -/
def bobCoins (X : F2 → K.Side G m t) : F2 → (Fin (K.r t) → Fin (m t) → (G t).BobCoins) × K.Secret t :=
  fun β => (fun i j => ((X β).1 i j).1, (X β).2)

/-- The coins of the two parties, from the coins for the chosen side and for the other. -/
def coins (z : K.Chosen G m t × K.Side G m t) : Str (B.length t) × Str (A.length t) :=
  (B.write t (K.bobCoins t (arrange σ (K.real t z.1) z.2)),
    A.write t (fun i j => (z.1.1 i j).2, fun i j => (z.2.1 i j).2))

theorem law_coins : law (K.coins t σ B A) = unif _ := by
  refine law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun z => ((fun i j => ((B.read t z.1 σ).1 i j, (A.read t z.2).1 i j), (B.read t z.1 σ).2),
        (fun i j => ((B.read t z.1 (σ + 1)).1 i j, (A.read t z.2).2 i j), (B.read t z.1 (σ + 1)).2)),
      fun z => by simp [coins, bobCoins, arrange, real, executeAll, execute], fun z => ?_⟩)
  refine Prod.ext ((congrArg _ (funext fun β => ?_)).trans (B.write_read t z.1)) (A.write_read t z.2)
  unfold bobCoins arrange
  split_ifs with same
  exacts [same ▸ rfl, congrArg (B.read t z.1) (F2.add_one_eq_of_ne same)]

/-- The two records in an execution with these coins. -/
def records (z : K.Chosen G m t × K.Side G m t) : F2 → K.Record G m t :=
  fun β => K.record t (μ β) (arrange σ (K.real t z.1) z.2 β)

/-- The complaint in that execution. -/
def objection (z : K.Chosen G m t × K.Side G m t) : F2 × F2 :=
  K.complaint t σ (fun i j => (z.1.1 i j).2) (fun i β => (K.records t μ σ z β).1 i) fun β => (K.records t μ σ z β).2

theorem exchangeUpTo_last {p : Params} (G : Generator p) {m : ℕ} (τ : G.Exchange m) : G.exchangeUpTo (2 * p.L) τ = τ :=
  funext fun β => by simp [exchangeUpTo, upTo_last]

theorem messages_eq (z : K.Chosen G m t × K.Side G m t) :
    let P := (K.transfer t B A M).run μ σ
    let κ := (K.objection t μ σ z, (K.objection t μ σ z).1 * μ (K.objection t μ σ z).2)
    P.view (K.coins t σ B A z).1 (K.coins t σ B A z).2 = K.spell t B A M (K.records t μ σ z) κ ∧
      M.last t (P.transcript (K.coins t σ B A z).1 (K.coins t σ B A z).2) =
        K.message t (K.records t μ σ z) κ (2 * (p t).L + 2) := by
  intro P κ
  let X := arrange σ (K.real t z.1) z.2
  have sides (i) : (fun β => (X β).1 i) = arrange σ ((G t).executeAll (z.1.1 i)) (z.2.1 i) :=
    comp_arrange (fun _ (x : K.Side G m t) => x.1 i) σ ..
  have said (i) : (fun β => (K.records t μ σ z β).1 i) = (G t).exchange (fun β => (X β).2.1 i) fun β => (X β).1 i := rfl
  refine M.view_eq P (K.message t (K.records t μ σ z) κ) (f := K.senderSays t μ (K.bobCoins t X))
    (g := K.receiverSays t σ (fun i j => (z.1.1 i j).2, fun i j => (z.2.1 i j).2))
    (by simp [P, X, Transfer.run, transfer, coins]) (by simp [P, Transfer.run, transfer, coins]) (fun τ => ?_)
    (fun n => ?_) (fun n => ?_) rfl
  · refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (by simp [senderSays, message]))
    simp only [senderSays, message, said, Nat.not_lt_zero, ite_false, Nat.zero_min]
    exact (G t).senderSays_zero _ (fun β => (X β).1 i) _
  · by_cases late : 2 * (p t).L < 2 * n + 1
    · have after : min (2 * n) (2 * (p t).L) = 2 * (p t).L := by omega
      have after' : min (2 * n + 1) (2 * (p t).L) = 2 * (p t).L := by omega
      have same : 2 * (p t).L + 1 < 2 * n ↔ 2 * (p t).L + 1 < 2 * n + 1 := by omega
      simp only [receiverSays, message, ite_eq_left late, after, after', same, exchangeUpTo_last]
      rfl
    · have before : min (2 * n) (2 * (p t).L) = 2 * n := by omega
      have before' : min (2 * n + 1) (2 * (p t).L) = 2 * n + 1 := by omega
      have same : 2 * (p t).L + 1 < 2 * n ↔ 2 * (p t).L + 1 < 2 * n + 1 := by omega
      simp only [receiverSays, message, ite_eq_right late, before, before', same, said, sides]
      exact Prod.ext (funext fun i => (G t).receiverSays_upTo _ σ (z.1.1 i) (z.2.1 i) n) rfl
  · by_cases late : 2 * (p t).L < 2 * n + 2
    · have after : min (2 * n + 1) (2 * (p t).L) = 2 * (p t).L := by omega
      have after' : min (2 * n + 2) (2 * (p t).L) = 2 * (p t).L := by omega
      have heard : 2 * (p t).L < 2 * n + 1 := by omega
      have answered : 2 * (p t).L + 1 < 2 * n + 2 := by omega
      simp only [senderSays, message, ite_eq_left late, ite_eq_left heard, ite_eq_left answered, after, after']
      rfl
    · have before : min (2 * n + 1) (2 * (p t).L) = 2 * n + 1 := by omega
      have before' : min (2 * n + 2) (2 * (p t).L) = 2 * n + 2 := by omega
      have answered : ¬2 * (p t).L + 1 < 2 * n + 2 := by omega
      simp only [senderSays, message, ite_eq_right late, ite_eq_right answered, before, before', said]
      exact Prod.ext (funext fun i => (G t).senderSays_upTo _ (fun β => (X β).1 i) n) rfl

/-! ## Correctness -/

/-- **The receiver is never wrong.** A string that gives the right public key also gives a secret key for it. -/
theorem error_eq_zero : ((K.transfer t B A M).run μ σ).error = 0 := by
  let T := K.transfer t B A M
  refine (pr_unif_prod fun z => μ σ ≠ T.output σ z.2 ((T.run μ σ).transcript z.1 z.2)).symm.trans ?_
  rw [← K.law_coins t σ B A, pr_law]
  refine Law.pr_eq_zero _ fun z wrong => wrong ?_
  change _ = K.output t σ _ (M.last t _)
  rw [(K.messages_eq t μ σ B A M z).2]
  have after : min (2 * (p t).L + 2) (2 * (p t).L) = 2 * (p t).L := by omega
  have chosen : (K.records t μ σ z σ).2 = K.box t (μ σ) z.1.2 := by simp [records, record, arrange, real]
  simp only [output, message, coins, Spelling.read_write, after, exchangeUpTo_last, Nat.lt_add_right_iff_pos, Nat.zero_lt_two,
    Nat.lt_add_one, ite_true, objection, complaint, chosen, box]
  split_ifs with right silent silent
  · rw [← right, K.opens]
  · exact absurd rfl silent
  · exact absurd silent one_ne_zero
  · exact (one_mul _).symm

/-- She complains only if one of the real batches goes wrong. -/
theorem pr_objection :
    ((unif (K.Chosen G m t × K.Side G m t)).pr fun z => K.objection t μ σ z ≠ 0) ≤ K.r t * (m t * (G t).error) := by
  have batch (i : Fin (K.r t)) : (law fun z : K.Chosen G m t × K.Side G m t => z.1.1 i) = unif _ :=
    (law_fst fun x : K.Chosen G m t => x.1 i).trans ((law_fst fun u : Fin (K.r t) → _ => u i).trans (law_apply i))
  have one (i : Fin (K.r t)) := (pr_unif_comp (batch i) _).trans_le ((G t).pr_xors_differ (m t))
  refine le_trans (Law.pr_mono _ fun z objects => ?_)
    ((Law.pr_exists_le_card_mul_const _ one).trans_eq (by rw [Fintype.card_fin]))
  by_contra agree
  push Not at agree
  refine objects (ite_eq_left ?_)
  have right : K.received t σ (fun i j => (z.1.1 i j).2) (fun i β => (K.records t μ σ z β).1 i) = z.1.2.1 :=
    funext fun i => by simp [received, records, record, arrange, real, agree i]
  rw [right]
  simp [records, record, arrange, real, box]

/-- So every view is close to what it would be without a complaint. -/
theorem close_view {X : Type} (mine : Str (B.length t) × Str (A.length t) → X) :
    Close (K.r t * (m t * (G t).error))
      ((unif (Str (B.length t) × Str (A.length t))).map fun z => (mine z, ((K.transfer t B A M).run μ σ).view z.1 z.2))
      (law fun z => (mine (K.coins t σ B A z), K.spell t B A M (K.records t μ σ z) 0)) := by
  rw [← K.law_coins t σ B A, law_map]
  refine (close_map_map (unif _) _ _).mono (le_trans ?_ (K.pr_objection t μ σ))
  refine Law.pr_mono _ fun z differ silent => differ ?_
  rw [(K.messages_eq t μ σ B A M z).1, silent]
  simp only [Prod.fst_zero, zero_mul]
  rfl

/-! ## The two views -/

/-- The sender's view, from his view of the two sides. -/
def senderSees (X : F2 → K.Side G m t) :=
  (B.write t (K.bobCoins t X), K.spell t B A M (fun β => K.record t (μ β) (X β)) 0)

/-- What the receiver sees of the side that she has not chosen. -/
def other (bit : F2) (y : K.Side G m t) : (Fin (K.r t) → Fin (m t) → Addresses (p t)) × K.Record G m t :=
  (fun i j => (y.1 i j).2, K.record t bit y)

/-- The same, with a given box and with uniform bits in place of the masked coins. -/
def disguise (b : K.Box t) (w : Fin (K.r t) → (Fin (m t) → (G t).Execution) × F2) :
    (Fin (K.r t) → Fin (m t) → Addresses (p t)) × K.Record G m t :=
  (fun i j => ((w i).1 j).2, fun i => ((G t).transcripts (w i).1, (w i).2), b)

/-- Her view when she learns `bit`, given what she sees of the other side. -/
def receiverGiven (bit : F2) (o : (Fin (K.r t) → Fin (m t) → Addresses (p t)) × K.Record G m t) :=
  law fun x : K.Chosen G m t =>
    (A.write t (fun i j => (x.1 i j).2, o.1), K.spell t B A M (arrange σ (K.record t bit (K.real t x)) o.2) 0)

def simulateReceiver (bit : F2) :=
  ((law (K.box t 0)).bind fun b => law (K.disguise (G := G) (m := m) t b)).bind (K.receiverGiven t σ B A M bit)

/-! ## Running times -/

section
variable {π : Power} (le : s.honest ≤ π) (hG : PGenerator enc G π) (hm : PTime enc m)
include hG

theorem ptime_messages : PTime enc fun t => (K.transfer t B A M).messages := by simp only [transfer]; ptime

include hm

theorem ptime_spell : PTime (ext enc fun t => F2 → K.Record G m t) fun x => K.spell x.1 B A M x.2 0 := by
  have := K.ptime_messages B A M hG
  obtain ⟨_, _, _, _⟩ := K.sizes
  unfold spell message
  ptime

include le

theorem time_record : Time (ext enc fun t => F2 × K.Side G m t) (fun x => K.record x.1 x.2.1 x.2.2) π := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  unfold record box
  relative [K.timeKey.mono le, K.timeLock.mono le]

theorem time_senderSees : Time (ext enc fun t => (F2 → F2) × (F2 → K.Side G m t))
    (fun x => K.senderSees x.1 x.2.1 B A M x.2.2) π := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  have := K.ptime_spell B A M hG hm
  unfold senderSees bobCoins
  relative [K.time_record le hG hm]

theorem sample_receiverGiven :
    Sample (ext enc fun t => (F2 × F2) × (Fin (K.r t) → Fin (m t) → Addresses (p t)) × K.Record G m t)
      (fun x => K.receiverGiven x.1 x.2.1.1 B A M x.2.1.2 x.2.2) π := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  have := K.ptime_spell B A M hG hm
  unfold receiverGiven real
  relative [K.time_record le hG hm]

theorem time_senderSays :
    Time (ext enc fun t => (F2 → (Fin (K.r t) → Fin (m t) → (G t).BobCoins) × K.Secret t) × ℕ × K.Talk G m t)
      (fun x => K.senderSays x.1 μ x.2.1 x.2.2.1 x.2.2.2) π := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  unfold senderSays box
  relative [K.timeKey.mono le, K.timeLock.mono le]

omit le in
theorem time_received :
    Time (ext enc fun t => (Fin (K.r t) → Fin (m t) → Block (p t)) × (Fin (K.r t) → (G t).Exchange (m t)))
      (fun x => K.received x.1 σ x.2.1 x.2.2) π := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  unfold received
  relative

theorem time_receiverSays : Time
    (ext enc fun t => ((Fin (K.r t) → Fin (m t) → Block (p t)) × (Fin (K.r t) → Fin (m t) → Addresses (p t))) × ℕ ×
      K.Talk G m t) (fun x => K.receiverSays x.1 σ x.2.1 x.2.2.1 x.2.2.2) π := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  unfold receiverSays complaint
  relative [K.timeKey.mono le, K.time_received σ hG hm]

theorem time_output : Time (ext enc fun t => (Fin (K.r t) → Fin (m t) → Block (p t)) × K.Talk G m t)
    (fun x => K.output x.1 σ x.2.1 x.2.2) π := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  unfold output
  relative [K.timeUnlock.mono le, K.time_received σ hG hm]

end

theorem honest_le_honest : s.honest ≤ s.honest := fun O hO => ⟨O, hO, .refl O⟩

theorem isEfficient (hG : PGenerator enc G s.honest) (hm : PTime enc m) :
    IsEfficientProtocol s fun t => (K.transfer t B A M).run μ σ := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  refine ⟨fun _ => ⟨rfl, rfl⟩, PTime.polyTime (by simp only [Transfer.run, transfer]; ptime), ?_, ?_, ?_, ?_⟩ <;>
    simp only [Setting.deterministic_iff, Transfer.run, transfer, Function.uncurry]
  · relative [K.time_senderSays μ honest_le_honest hG hm]
  · relative [K.time_receiverSays σ honest_le_honest hG hm]
  · relative
  · relative [K.time_output σ honest_le_honest hG hm]

/-! ## Security -/

section
variable (hG : PGenerator enc G s.hostile) (batch : SecureBatch s.hostile G m)
include hG batch

theorem real_looks_simulated : LooksLike s.hostile (fun t => law (K.real (G := G) (m := m) t)) fun _ => unif _ := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  have hm := batch.size
  refine ((batch.alike.iid K.r).bind fun t e => law fun y : K.Secret t => (e, y)).congr (fun t => ?_) fun t => ?_
  · rw [Law.iid, ← law_pi_eq_pi]
    exact law_prod _
  · rw [← unif_fun]
    exact unif_prod

/-- The masked coins of a simulated side tell nothing about its key pair, so its box keeps its secret. -/
theorem other_looks_disguised (bit : F2) : LooksLike s.hostile (fun t => law (K.other (G := G) (m := m) t bit))
    fun t => (law (K.box t 0)).bind fun b => law (K.disguise (G := G) (m := m) t b) := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  have hm := batch.size
  have key := K.timeKey.mono s.honest_le
  have lock := K.timeLock.mono s.honest_le
  -- One masked coin, together with the coin itself.
  have one : LooksLike s.hostile
      (fun t => law fun w : (Fin (m t) → (G t).Execution) × F2 =>
        (((fun j => (w.1 j).2, (G t).transcripts w.1), (G t).bobXor w.1 + w.2), w.2))
      fun t => law fun w : ((Fin (m t) → (G t).Execution) × F2) × F2 =>
        (((fun j => (w.1.1 j).2, (G t).transcripts w.1.1), w.1.2), w.2) := by
    refine (LooksLike.bind batch.simulated fun _ z => law fun x : F2 => ((z.1, z.2 + x), x)).congr
      (fun t => law_prod _) fun t => ?_
    rw [← law_comp_fst (e := fun (x : F2) (w : (Fin (m t) → (G t).Execution) × F2) => (w.1, w.2 + x)) fun x =>
      law_bijective ((Equiv.refl _).prodCongr (Equiv.addRight x)).bijective, law_prod, unif_prod]
    rfl
  have many := (one.iid K.r).bind (fun t a => law fun ρ : Str (K.r' t) =>
    ((fun i => (a i).1.1.1, fun i => ((a i).1.1.2, (a i).1.2), K.box t bit (fun i => (a i).2, ρ)) :
      (Fin (K.r t) → Fin (m t) → Addresses (p t)) × K.Record G m t)) (by unfold box; relative)
  have boxes := (K.hides bit).bind (fun t b => law (K.disguise (G := G) (m := m) t b)) (by unfold disguise; relative)
  refine (many.congr (fun t => ?_) fun t => ?_).trans boxes
  · rw [Law.iid, ← law_pi_eq_pi, law_bind]
    exact (law_equiv ⟨fun q : (Fin (K.r t) → (Fin (m t) → (G t).Execution) × F2) × Str (K.r' t) =>
      ((fun i => (q.1 i).1, fun i => (q.1 i).2, q.2) : K.Side G m t), fun y => (fun i => (y.1 i, y.2.1 i), y.2.2),
      fun _ => rfl, fun _ => rfl⟩ _).symm.trans (law_prod _)
  · rw [Law.iid, ← law_pi_eq_pi, law_bind, law_bind]
    refine (law_prod fun q : K.Secret t × (Fin (K.r t) → (Fin (m t) → (G t).Execution) × F2) =>
      K.disguise t (K.box t bit q.1) q.2).symm.trans ?_
    exact (law_equiv ⟨fun q : (Fin (K.r t) → ((Fin (m t) → (G t).Execution) × F2) × F2) × Str (K.r' t) =>
      (((fun i => (q.1 i).2, q.2), fun i => (q.1 i).1) : K.Secret t × (Fin (K.r t) → (Fin (m t) → (G t).Execution) × F2)),
      fun y => (fun i => (y.2 i, y.1.1 i), y.1.2), fun _ => rfl, fun _ => rfl⟩ _).symm.trans (law_prod _)

variable (correct : IsCorrect G)
include correct

omit hG in
theorem negligible_objection : Negligible fun t => K.r t * (m t * (G t).error) :=
  (correct.poly_mul (polyBounded_of_pbound batch.size.pbound)).poly_mul (polyBounded_of_pbound K.sizes.1.pbound)

theorem sender_learns_nothing : LooksLike s.hostile (fun t => (K.transfer t B A M).senderView μ σ)
    fun t => law (K.senderSees t μ B A M) := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  have hm := batch.size
  have := K.time_senderSees B A M s.honest_le hG hm
  refine (LooksLike.of_statDist ((K.negligible_objection batch correct).of_le (.of_forall fun t =>
    (abs_of_nonneg (statDist_nonneg ..)).trans_le (K.close_view t μ σ B A M Prod.fst).statDist_le))).trans ?_
  exact ((K.real_looks_simulated hG batch).bind (fun t x => law fun y => K.senderSees t μ B A M (arrange σ x y))
    (by relative)).congr (fun t => law_prod _)
      fun t => (law_comp (law_bijective (arrange_bijective σ)) _).symm.trans (law_prod _)

theorem receiver_learns_one_bit : LooksLike s.hostile (fun t => (K.transfer t B A M).receiverView μ σ)
    fun t => K.simulateReceiver t σ B A M (μ σ) := by
  have := K.sample_receiverGiven B A M s.honest_le hG batch.size
  refine (LooksLike.of_statDist ((K.negligible_objection batch correct).of_le (.of_forall fun t =>
    (abs_of_nonneg (statDist_nonneg ..)).trans_le (K.close_view t μ σ B A M Prod.snd).statDist_le))).trans ?_
  refine ((K.other_looks_disguised hG batch (μ (σ + 1))).bind (K.receiverGiven · σ B A M (μ σ))).congr (fun t => ?_)
    fun _ => rfl
  rw [law_prod', law_bind]
  refine Law.bind_congr _ fun y => law_congr fun x => Prod.ext rfl ?_
  exact congrArg (K.spell t B A M · 0) (comp_arrange (fun β => K.record t (μ β)) σ (K.real t x) y)

end

theorem isTransfer (efficient : IsEfficient s G) (correct : IsCorrect G) (batch : SecureBatch s.hostile G m) :
    IsTransfer s fun t => K.transfer t B A M := by
  obtain ⟨_, _, _, _⟩ := K.sizes
  have hm := batch.size
  have hG := isEfficient_iff.1 efficient
  have := K.ptime_messages B A M hG
  exact
    { efficient μ σ := K.isEfficient μ σ B A M hG hm
      correct μ σ := by simpa only [error_eq_zero] using Negligible.zero
      sender := ⟨fun t μ => law (K.senderSees t μ B A M),
        Sample.randomized (by relative [K.time_senderSees B A M honest_le_honest hG hm]),
        fun μ σ => (K.sender_learns_nothing μ σ B A M efficient.hostile batch correct).indistinguishable⟩
      receiver := ⟨fun t x => K.simulateReceiver t x.1 B A M x.2,
        Sample.randomized (by
          unfold simulateReceiver disguise box
          relative [K.timeKey, K.timeLock, K.sample_receiverGiven B A M honest_le_honest hG hm]),
        fun μ σ => (K.receiver_learns_one_bit μ σ B A M efficient.hostile batch correct).indistinguishable⟩ }

end Vault

/-- **Section 8.1.** A secure generator and an encryption scheme that never errs give an oblivious transfer that never
errs. -/
theorem exists_errorFree_transfer {s : Setting} {p : ℕ → Params} {G : ∀ t, Generator (p t)} (efficient : IsEfficient s G)
    (secure : IsSecure s G) {pk sk c : ℕ → ℕ} {E : ∀ t, Encryption (Str (pk t)) (Str (sk t)) F2 (Str (c t))}
    (encrypts : IsEncryption s E) (exact : ∀ t, (E t).Correct 0) :
    ∃ (a b m : ℕ → ℕ) (T : ∀ t, Transfer (a t) (b t) (m t)), IsTransfer s T ∧ ∀ t μ σ, ((T t).run μ σ).error = 0 := by
  obtain ⟨K⟩ := exists_vault encrypts exact
  obtain ⟨m, batch⟩ := secure.exists_secureBatch efficient
  obtain ⟨_, _, _, _⟩ := K.sizes
  have hm := batch.size
  have hG := efficient.hostile
  obtain ⟨B⟩ := Spelling.nonempty fun t => F2 → (Fin (K.r t) → Fin (m t) → (G t).BobCoins) × K.Secret t
  obtain ⟨A⟩ := Spelling.nonempty fun t =>
    (Fin (K.r t) → Fin (m t) → Block (p t)) × (Fin (K.r t) → Fin (m t) → Addresses (p t))
  obtain ⟨M⟩ := Spelling.nonempty fun t => K.Talk G m t
  exact ⟨_, _, _, _, K.isTransfer B A M efficient secure.correct batch, fun t μ σ => K.error_eq_zero t μ σ B A M⟩

end WhiteBox
