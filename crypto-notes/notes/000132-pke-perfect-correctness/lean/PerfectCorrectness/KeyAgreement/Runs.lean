import PerfectCorrectness.Definitions
import Shared.Cryptography.Basic
import Shared.Cryptography.PublicKey.ProtocolOperations

/-!
# A protocol as its last speaker and its listener see it

What matters to us is not who speaks first but who speaks last, since only the last speaker can add to the conversation
without sending another message. This file describes a run in these terms, and shows what three simple operations do to
it: running copies, changing the keys, and changing where the secrets come from.
-/

noncomputable section
namespace PerfectCorrectness.KeyAgreement
open Complexity Cryptography Filter Shared

section OneLength
variable {A A' B B' M M' K K' : Type} (P : Protocol A B M K)

/-- The key of the party who sends the last message. -/
def speakerKey (a : A) (b : B) : K :=
  if P.messages % 2 = 1 then P.keyA a (P.transcript a b) else P.keyB b (P.transcript a b)

/-- The key of the other party. -/
def listenerKey (a : A) (b : B) : K :=
  if P.messages % 2 = 1 then P.keyB b (P.transcript a b) else P.keyA a (P.transcript a b)

/-- The law of a run: all the messages, the last speaker's key and the listener's key. -/
def runs : Law ((Fin P.messages → M) × K × K) :=
  P.secretA.bind fun a => P.secretB.map fun b => (P.view a b, speakerKey P a b, listenerKey P a b)

theorem lastSession_eq_runs : lastSession P = (runs P).map fun r => (r.1, r.2.1) := rfl

theorem error_eq_runs : P.error = (runs P).pr fun r => r.2.1 ≠ r.2.2 :=
  P.secretA.ex_congr fun a => P.secretB.pr_congr (F := fun b => speakerKey P a b ≠ listenerKey P a b) fun b => by
    unfold speakerKey listenerKey
    split_ifs
    exacts [Iff.rfl, ne_comm]

/-- The last speaker's key looks uniform to an eavesdropper of size `S`. -/
abbrev KeyHidden [Bits M] [Bits K] [Finite K] [Nonempty K] (S : ℕ) (ε : ℝ) : Prop := PseudorandomGiven (lastSession P) S ε

variable {P}

/-- If a part `φ` of each message of `Q` is chosen as in `P`, then these parts form a conversation of `P`. -/
theorem history_map {Q : Protocol A' B' M' K'} {a b a' b'} {φ : M' → M}
    (h : ∀ t, φ (Q.next a' b' t) = P.next a b (t.map φ)) (i : ℕ) : (Q.history a' b' i).map φ = P.history a b i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Protocol.history, List.map_append, List.map_singleton, h, ih]

theorem history_congr {Q : Protocol A' B' M K'} {a b a' b'} (h : ∀ t, Q.next a' b' t = P.next a b t) (i : ℕ) :
    Q.history a' b' i = P.history a b i := by
  simpa using history_map (φ := id) (by simpa using h) i

/-! ## Whose key is hidden -/

section
variable [Bits M] [Bits K] [Finite K] [Nonempty K] {S : ℕ} {ε : ℝ}

omit [Bits M] [Bits K] [Finite K] [Nonempty K] in
theorem close_session (P : Protocol A B M K) : Close P.error P.session (lastSession P) :=
  (close_map_map (P.secretA.prod P.secretB) (fun s => (P.view s.1 s.2, P.keyA s.1 (P.transcript s.1 s.2)))
    fun s => (P.view s.1 s.2, speakerKey P s.1 s.2)).mono <| (P.secretA.prod P.secretB).pr_mono
      (E' := fun s => P.keyA s.1 (P.transcript s.1 s.2) ≠ P.keyB s.2 (P.transcript s.1 s.2)) fun s differ agree =>
      differ (by simp [speakerKey, agree])

/-- The library asks that Alice's key be hidden. Up to the error of the protocol, this is the same. -/
theorem secure_of_keyHidden (h : KeyHidden P S ε) : P.Secure S (P.error + ε) := (close_session P).indist.trans h

theorem keyHidden_of_secure (h : P.Secure S ε) : KeyHidden P S (P.error + ε) := (close_session P).symm.indist.trans h

end

/-! ## Copies -/

section
variable {ι : Type} [Fintype ι]

theorem view_copies (join : (ι → K) → K') (a b) : (P.copies join).view a b = fun j i => P.view (a i) (b i) j := by
  funext j i
  simp only [Protocol.view, Protocol.next_copies, Protocol.history_copies]

theorem speakerKey_copies (join : (ι → K) → K') (a b) :
    speakerKey (P.copies join) a b = join fun i => speakerKey P (a i) (b i) := by
  simp only [speakerKey, Protocol.transcript, Protocol.history_copies]
  split_ifs <;> rfl

theorem listenerKey_copies (join : (ι → K) → K') (a b) :
    listenerKey (P.copies join) a b = join fun i => listenerKey P (a i) (b i) := by
  simp only [listenerKey, Protocol.transcript, Protocol.history_copies]
  split_ifs <;> rfl

variable (P ι) in
/-- Independent copies run side by side, and each party keeps all its keys. -/
abbrev parallel : Protocol (ι → A) (ι → B) (ι → M) (ι → K) := P.copies fun k => k

theorem runs_parallel : runs (parallel P ι) =
    ((runs P).iid ι).map fun r => (fun j i => (r i).1 j, fun i => (r i).2.1, fun i => (r i).2.2) := by
  simp only [runs, view_copies, speakerKey_copies, listenerKey_copies, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

theorem error_parallel : (parallel P ι).error ≤ Fintype.card ι * P.error := by
  rw [error_eq_runs, error_eq_runs, runs_parallel, Law.pr_map]
  exact (Law.pr_exists_le_card_mul_const _ fun i => (Law.pr_pi_apply (fun _ : ι => runs P) i _).le).trans'
    (Law.pr_mono _ fun _ => Function.ne_iff.1)

theorem KeyHidden.parallel [Bits M] [Bits K] [Finite K] [Nonempty K] {S : ℕ} {ε : ℝ} (h : KeyHidden P S ε) :
    KeyHidden (parallel P ι) S (Fintype.card ι * ε) := by
  have hybrid := (Indist.iid h ι).map_proj (f := fun r => (fun j i => (r i).1 j, fun i => (r i).2)) (by fun_prop)
  simp only [lastSession_eq_runs, Law.map_map, Law.iid, Law.pi_map, Law.pi_prod] at hybrid
  rw [KeyHidden, PseudorandomGiven, lastSession_eq_runs, runs_parallel, unif_fun]
  exact hybrid

end

/-! ## Other keys -/

variable (P) in
/-- Each party applies `f` to its key. -/
@[reducible] def mapKey (f : K → K') : Protocol A B M K' :=
  { P with keyA := fun a t => f (P.keyA a t), keyB := fun b t => f (P.keyB b t) }

theorem runs_mapKey (f : K → K') : runs (mapKey P f) = (runs P).map fun r => (r.1, f r.2.1, f r.2.2) := by
  have same (a b i) : (mapKey P f).history a b i = P.history a b i := history_congr (fun _ => by rfl) i
  unfold runs Protocol.view
  simp only [speakerKey, listenerKey, Protocol.transcript, same, ← apply_ite f]
  rfl

theorem error_mapKey (f : K → K') : (mapKey P f).error ≤ P.error := by
  rw [error_eq_runs, error_eq_runs, runs_mapKey, Law.pr_map]
  exact Law.pr_mono _ fun _ => mt (congrArg f)

/-- A part of a hidden key is hidden. -/
theorem KeyHidden.mapKey [Bits M] [Bits K] [Finite K] [Nonempty K] [Bits K'] [Finite K'] [Nonempty K'] {S : ℕ} {ε : ℝ}
    (h : KeyHidden P S ε) {f : K → K'} (part : IsProj f) (uniform : law f = unif K') : KeyHidden (mapKey P f) S ε := by
  rw [KeyHidden, PseudorandomGiven, lastSession_eq_runs, runs_mapKey, ← uniform]
  exact Indist.map_proj h (f := fun r => (r.1, f r.2)) (by fun_prop)

/-! ## Other secrets -/

variable [Finite A'] [Nonempty A'] [Finite B'] [Nonempty B']

variable (P) in
/-- The parties start from uniform seeds, and derive their secrets from these with `f` and `g`. -/
@[reducible] def seeded (f : A' → A) (g : B' → B) : Protocol A' B' M K where
  secretA := unif A'
  secretB := unif B'
  messages := P.messages
  sayA a := P.sayA (f a)
  sayB b := P.sayB (g b)
  keyA a := P.keyA (f a)
  keyB b := P.keyB (g b)

theorem runs_seeded (f : A' → A) (g : B' → B) : runs (seeded P f g) =
    ((law f).prod (law g)).map fun s => (P.view s.1 s.2, speakerKey P s.1 s.2, listenerKey P s.1 s.2) := by
  have same (a b i) : (seeded P f g).history a b i = P.history (f a) (g b) i := history_congr (fun _ => by rfl) i
  unfold runs Protocol.view
  simp only [speakerKey, listenerKey, Protocol.transcript, same]
  rfl

theorem runs_seeded_of_law {f : A' → A} {g : B' → B} (hf : P.secretA = law f) (hg : P.secretB = law g) :
    runs (seeded P f g) = runs P := by
  rw [runs_seeded, ← hf, ← hg]
  rfl

end OneLength

/-! ## Families of protocols -/

section Efficiency
variable {A A' B B' M K K' : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)] [∀ n, Coded (K n)]
  {P : ∀ n, Protocol (A n) (B n) (M n) (K n)} (h : Protocol.IsEfficient P)
include h

theorem isEfficient_comp {κ : ℕ → ℕ} (hκ : PTime enc κ) : Protocol.IsEfficient fun n => P (κ n) := by
  have messages := h.messages.ptime.pull κ hκ
  refine ⟨?_, ?_, ?_, Protocol.short_iff_bounded.2 ((Protocol.short_iff_bounded.1 h.short).pull κ hκ), ?_, ?_, ?_, ?_⟩ <;>
    efficient [h.secretA.call, h.secretB.call, h.sayA.call₂, h.sayB.call₂, h.keyA.call₂, h.keyB.call₂]

theorem isEfficient_parallel {N : ℕ → ℕ} (hN : PTime enc N) : Protocol.IsEfficient fun n => parallel (P n) (Fin (N n)) :=
  h.copies hN (by efficient)

theorem isEfficient_mapKey [∀ n, Coded (K' n)] {f : ∀ n, K n → K' n} (hf : Efficient f) :
    Protocol.IsEfficient fun n => mapKey (P n) (f n) :=
  ⟨h.secretA, h.secretB, h.messages, h.short, h.sayA, h.sayB, by efficient [hf.call, h.keyA.call₂],
    by efficient [hf.call, h.keyB.call₂]⟩

theorem isEfficient_seeded {a b : ℕ → ℕ} {f : ∀ n, Str (a n) → A n} {g : ∀ n, Str (b n) → B n} (ha : PTime enc a)
    (hb : PTime enc b) (hf : Efficient f) (hg : Efficient g) : Protocol.IsEfficient fun n => seeded (P n) (f n) (g n) := by
  refine ⟨?_, ?_, h.messages, h.short, ?_, ?_, ?_, ?_⟩ <;>
    efficient [hf.call, hg.call, h.sayA.call₂, h.sayB.call₂, h.keyA.call₂, h.keyB.call₂]

end Efficiency

/-- The keys of polynomially many independent copies are hidden together. -/
theorem keyHidden_parallel {L : Level} [L.IsStandard] {A B M : ℕ → Type} [∀ n, Bits (M n)]
    {P : ∀ n, Protocol (A n) (B n) (M n) F2} (h : L fun n => KeyHidden (P n)) {N : ℕ → ℕ} (hN : PTime enc N) :
    L fun n => KeyHidden (parallel (P n) (Fin (N n))) :=
  Level.of_reduces h <| .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (polyBounded_of_pbound hN.pbound) <|
    .of_forall fun _ _ _ _ h => (KeyHidden.parallel h).mono (by omega) (by simp)

end PerfectCorrectness.KeyAgreement
