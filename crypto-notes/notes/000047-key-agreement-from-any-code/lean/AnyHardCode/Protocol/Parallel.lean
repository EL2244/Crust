import AnyHardCode.Protocol.Lengths
import AnyHardCode.Protocol.Sessions
import Shared.Cryptography.PublicKey.Transcripts

/-! # Choosing protocols at random, and adding their keys

Alice draws `ω` and sends it. The parties then run the protocols `P ω 0, …, P ω (R - 1)` in parallel, and each outputs the sum
of its bits. For Corollary 6.2(b) she draws codes (in the paper Bob does), and for Theorem 12.1 she draws layouts. -/

noncomputable section
namespace AnyHardCode.Parallel
open Complexity Cryptography

variable {Ω : Type} {R : ℕ}

/-- A message is Alice's choice, or one message from each protocol. -/
abbrev Message (Ω : Type) : Type := Ω ⊕ List Word

/-- Alice's choice, an empty answer, and then the first `L` messages of all the protocols. -/
def interleave (ω : Ω) (ts : Fin R → List Word) (L : ℕ) : List (Message Ω) :=
  .inl ω :: .inr [] :: (List.range L).map fun j => .inr (List.ofFn fun k => (ts k).getD j [])

/-- The session that is made of one session of each protocol. -/
def combine (ω : Ω) (L : ℕ) (o : Fin R → Session Word) : Session (Message Ω) :=
  (interleave ω (fun k => (o k).1) L, ∑ k, (o k).2.1, ∑ k, (o k).2.2)

variable (setup : Law Ω) (P : Ω → Fin R → BitAgreement) (L : ℕ)

/-- The sessions of the combined protocol, when none of its parts has more than `L` messages. -/
def combined : Law (Session (Message Ω)) := setup.bind fun ω => (Law.pi fun k => sessions (P ω k)).map (combine ω L)

theorem combined_one (P : Ω → Fin 1 → BitAgreement) : combined setup P L =
    setup.bind fun ω => (sessions (P ω 0)).map fun o => (interleave ω (fun _ : Fin 1 => o.1) L, o.2) := by
  refine Law.bind_congr _ fun ω => ?_
  rw [← Law.pi_map_apply (fun k => sessions (P ω k)) 0, Law.map_map]
  exact Law.map_congr _ fun o => by simp [combine, interleave, Fin.sum_univ_succ]

/-! ## The parties -/

/-- The messages of protocol `k` so far. -/
def extract (k : ℕ) (t : List (Message Ω)) : List Word := (t.drop 2).map fun m => (m.getRight?.getD []).getD k []

/-- The next message of a party that says `f ω k` in protocol `k`. -/
def say (f : Ω → Fin R → List Word → Word) (t : List (Message Ω)) : Message Ω :=
  .inr <| (t.head?.bind fun m => m.getLeft?).elim [] fun ω => if t.length < 2 then [] else
    List.ofFn fun k : Fin R => if t.length - 2 < (P ω k).messages then f ω k (extract k t) else []

/-- The bit of a party that outputs `f ω k` in protocol `k`. -/
def key (f : Ω → Fin R → List Word → F2) (t : List (Message Ω)) : F2 :=
  (t.head?.bind fun m => m.getLeft?).elim 0 fun ω => ∑ k : Fin R, f ω k ((extract k t).take (P ω k).messages)

variable {U V : Type} [Finite U] [Nonempty U] [Finite V] [Nonempty V] (f : Ω × Fin R → U → Word) (g : Ω × Fin R → V → Word)

/-- The parties draw coins in advance, and make their secrets from them by `f` and `g` once `ω` is known. -/
def protocol : Protocol (Ω × (Fin R → U)) (Fin R → V) (Message Ω) F2 where
  secretA := setup.prod ((unif U).iid (Fin R))
  secretB := (unif V).iid (Fin R)
  messages := L + 2
  sayA a t := if t.length = 0 then .inl a.1 else say P (fun ω k t => (P ω k).sayA (f (ω, k) (a.2 k)) t) t
  sayB b t := say P (fun ω k t => (P ω k).sayB (g (ω, k) (b k)) t) t
  keyA a t := key P (fun ω k t => (P ω k).keyA (f (ω, k) (a.2 k)) t) t
  keyB b t := key P (fun ω k t => (P ω k).keyB (g (ω, k) (b k)) t) t

section
variable (Q : BitAgreement) (a b : Word)

theorem transcript_getD (j : ℕ) :
    (Q.transcript a b).getD j [] = if j < Q.messages then Q.next a b (Q.history a b j) else [] := by
  split_ifs with h <;> simp [← Q.ofFn_view, Protocol.view, h]

theorem transcript_prefix {i : ℕ} (h : i ≤ Q.messages) :
    ((List.range i).map fun j => (Q.transcript a b).getD j []) = Q.history a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.map_append, ih (by omega), List.map_singleton, transcript_getD, ite_eq_left (by omega)]
    rfl

end

theorem head_interleave (ω : Ω) (ts : Fin R → List Word) :
    ((interleave ω ts L).head?.bind fun m => m.getLeft?) = some ω := by
  simp [interleave]

theorem extract_interleave (ω : Ω) (ts : Fin R → List Word) (k : Fin R) :
    extract k (interleave ω ts L) = (List.range L).map fun j => (ts k).getD j [] := by
  simp [extract, interleave]

theorem history_protocol (ω : Ω) (u : Fin R → U) (v : Fin R → V) (i : ℕ) :
    (protocol setup P L f g).history (ω, u) v (i + 2) =
      interleave ω (fun k => (P ω k).transcript (f (ω, k) (u k)) (g (ω, k) (v k))) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Protocol.history, ih]
    generalize hts : (fun k => (P ω k).transcript (f (ω, k) (u k)) (g (ω, k) (v k))) = ts
    have length : (interleave ω ts i).length = i + 2 := by simp [interleave]
    have said (h : Ω → Fin R → List Word → Word) : say P h (interleave ω ts i) = .inr (List.ofFn fun k =>
        if i < (P ω k).messages then h ω k ((P ω k).history (f (ω, k) (u k)) (g (ω, k) (v k)) i) else []) := by
      rw [say, head_interleave, Option.elim_some, length]
      refine congrArg Sum.inr ((ite_eq_right (by omega)).trans (congrArg List.ofFn (funext fun k => ?_)))
      rw [Nat.add_sub_cancel, extract_interleave, ← hts]
      split_ifs with lt
      · rw [transcript_prefix _ _ _ lt.le]
      · rfl
    have next : (protocol setup P L f g).next (ω, u) v (interleave ω ts i) = .inr (List.ofFn fun k => (ts k).getD i []) := by
      simp only [Protocol.next, protocol, said, length, Nat.add_mod_right, ite_eq_right (Nat.succ_ne_zero (i + 1))]
      simp only [← hts, transcript_getD, Protocol.next, Protocol.history_length]
      by_cases even : i % 2 = 0 <;> simp only [even, ite_true, ite_false]
    rw [next]
    simp [interleave, List.range_succ]

theorem sessions_protocol (short : ∀ ω k, (P ω k).messages ≤ L) (alice : ∀ ω k, (P ω k).secretA = law (f (ω, k)))
    (bob : ∀ ω k, (P ω k).secretB = law (g (ω, k))) : sessions (protocol setup P L f g) = combined setup P L := by
  let one (Q : BitAgreement) (a b : Word) : Session Word :=
    (Q.transcript a b, Q.keyA a (Q.transcript a b), Q.keyB b (Q.transcript a b))
  have parts (ω k) : sessions (P ω k) =
      (unif U).bind fun u => (unif V).map fun v => one (P ω k) (f (ω, k) u) (g (ω, k) v) := by
    rw [sessions, alice, bob]
    rfl
  simp only [combined, parts, Law.pi_bind, Law.pi_map]
  refine Law.ext' fun φ => setup.ex_congr fun ω => ((unif U).iid (Fin R)).ex_congr fun u =>
    ((unif V).iid (Fin R)).ex_congr fun v => congrArg φ ?_
  have keys (h : Ω → Fin R → List Word → F2) : key P h ((protocol setup P L f g).transcript (ω, u) v) =
      ∑ k, h ω k ((P ω k).transcript (f (ω, k) (u k)) (g (ω, k) (v k))) := by
    refine (congrArg (key P h) (history_protocol setup P L f g ω u v L)).trans ?_
    rw [key, head_interleave, Option.elim_some]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [extract_interleave, ← List.map_take, List.take_range, Nat.min_eq_left (short ω k), transcript_prefix _ _ _ le_rfl]
    rfl
  exact Prod.ext (history_protocol setup P L f g ω u v L)
    (Prod.ext (keys fun ω k t => (P ω k).keyA (f (ω, k) (u k)) t) (keys fun ω k t => (P ω k).keyB (g (ω, k) (v k)) t))

/-! ## The length of a transcript -/

theorem sum_getD_le : ∀ (L : ℕ) (t : List Word), ∑ j ∈ Finset.range L, (codeLength (t.getD j []) + 1) ≤ codeLength t + 2 * L
  | 0, _ => Nat.zero_le _
  | L + 1, [] => by simp [Length.nil]; omega
  | L + 1, w :: t => by
    have := sum_getD_le L t
    simp only [Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, Length.cons]
    omega

theorem length_interleave [Coded Ω] (ω : Ω) (ts : Fin R → List Word) : codeLength (interleave ω ts L) =
    codeLength ω + 10 + 6 * L + ∑ k, ∑ j ∈ Finset.range L, (codeLength ((ts k).getD j []) + 1) := by
  rw [interleave, Length.cons, Length.cons, Length.list (List.map ..), List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_comm]
  simp only [Function.comp_apply, Length.inl, Length.inr, Length.nil, Length.ofFn, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  ring

theorem length_combined [Coded Ω] {W : ℕ} (choice : ∀ ω : Ω, codeLength ω ≤ W) (parts : ∀ ω k, SendsAtMost (P ω k) W) :
    ∀ o ∈ (combined setup P L).support, codeLength o.1 ≤ (R + 1) * (W + 6 * L + 10) := by
  simp only [combined, Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi, sessions]
  rintro _ ⟨ω, -, o, ho, rfl⟩
  have each (k) : codeLength (o k).1 ≤ W := by
    obtain ⟨a, ha, b, hb, eq⟩ := ho k
    exact eq ▸ Nat.cast_le.1 (parts ω k a ha b hb)
  grw [combine, length_interleave, sum_getD_le, each, choice, Fin.sum_const, smul_eq_mul]
  ring_nf
  omega

end AnyHardCode.Parallel
