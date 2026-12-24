import Vrf.Transparency.Statement.Bytes.Scheme
import Vrf.Transparency.Statement.Wrapper
import Vrf.Nizk.Statement.Sum
import Vrf.Nizk.Statement.Reductions
import Vrf.Transparency.Statement.Privacy
import Vrf.Transparency.Statement.Published
import Vrf.Vole.Statement.Explain
/-! # Theorem 1 and Hiding for the hashes of ref.py and of the crate

One proof system holds all shapes: both sizes of key, proofs of knowledge, direct proofs and rotations. All of them call the
same points, and each point of Statement/Bytes/Text.lean has a uniform answer. -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Nizk
variable {cap : ℕ}

/-! ## The simulator and the extractor of one shape -/
namespace Form
variable {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L)
/-- The same hashes with a uniform salt. -/
@[reducible] def fresh : Ops (S := shape T z) L.rel Pt (Ans cap) := { F.ops 0 with nonce := sample (unif _) }
/-- The number of seeds that open the tree. -/
def seeds (c : G.Chal) : ℕ := (heap 2).count (fun x => x.2 = part c x.1) + (heap 3).count fun x => x.2 = part c x.1
/-- The answer x to the last call with the counter i passes: the counter as the proof holds it, and the challenge. -/
def pass (i x : ℕ) : Option (Word 39 × G.Chal) :=
  if field x 128 9 = 0 ∧ (bits spotNo x : G.Chal) ≠ 0 then some (word 39 (128 * i + field x 121 7), bits spotNo x) else none
/-- The first counter of the list that passes and whose opening fits, with one call for each counter. -/
def find (σ : Word 128) (a : Word 128 × Word 128) (h : ℕ) : List ℕ → Run cap (Option (Word 39 × G.Chal × List (Word 128)))
  | [] => pure none
  | i :: l => do
    let some y := pass i (← H 137 (.last h i)) | find σ a h l
    let some o ← F.fresh.T.reveal σ a 0 y.2 | find σ a h l
    pure (some (y.1, y.2, o))
/-- The prover that tries the first c counters. -/
def proveTo (c : ℕ) (coins : ℕ → Word 128) (s : L.St) (w : Bits T) : Run cap (Option Bytes) := do
  let σ := coins 0; let k ← (F.ops coins).coins s σ 0
  let r ← F.fresh.upto (s, L.say s (Sum.elim 0 w)) (Sum.elim 0 w) σ (← F.fresh.T.grow σ k.1 0) k.2
  Option.map (fun y => F.encode (coins := 0) { r.2 y.2.1 σ y.1 y.2.2 with }) <$> F.find σ k.1 r.1.1 (List.range c)
/-- The simulator draws the answers to all 2^32 last calls first, and writes them at its last digest. A query for a label is
a guess at the string. The extractor looks up leaves by their commitments. -/
def faker (c : ℕ) : Faker F.fresh where
  Plan := Fin (2 ^ 32) → Fin (2 ^ cap)
  Note := G.E → Bits T
  plan := unif _
  found p := (List.range c).findSome? fun i => (pass i ((p (.ofNat _ i)).val % 2 ^ 137)).filter (seeds ·.2 ≤ 106)
  install p h | .last h' i => if h' = h.1 ∧ i < 2 ^ 32 then some (p (.ofNat _ i)) else none | _ => none
  opening c := (unif (Fin (seeds c) → Word 128)).map List.ofFn
  blank _ := 0
  note := Ops.labels _
  guess σ _ l y := match y.1 with
    | .label σ' e x => if h : σ' = σ ∧ ∃ k, prodNo k = e then [bits F.at' x + l h.2.choose] else []
    | _ => []
  seed Q σ i j c := Q.findSome? fun y =>
    let t := val (fun _ => y.2) (F.fresh.leaf σ i j 0)
    if h : ∃ s : Word 128, y.1 = .leaf σ (leafNode i (index j)) s ∧ t.1 = c then some (h.choose, t) else none
end Form

/-! ## All shapes -/
/-- What a verifier of the crate checks. An input is given by its hash. -/
inductive Claim | key (p : Pub) | labels (p : Pub) (l : List (F320 × F320)) | rotation (old new : Pub) (l : List (F320 × F320))
def Claim.says : Claim → Says F320 F320 Pub | key p => .direct p [] | labels p l => .direct p l | rotation p p' l => .rotate p p' l
abbrev Keys2 (long : Bool) := Key long × Key long
/-- The keys open the public keys and give the labels. -/
def rel (s : Bool × Claim) (w : Σ long, Keys2 long) : Prop :=
  ∃ k ∈ pick s.1 w, (Alternating.labelling (S := Word 127) Nets.E).rel s.2.says k
/-- A statement in its shape. -/
structure Item (cap : ℕ) : Type 1 where
  (T R J W : Type) [finT : Fintype T] [finW : Fintype W] (z : Size) (L : Lists K (Empty ⊕ T) R J W z) (F : Form cap L) (s : L.St)
attribute [instance] Item.finT Item.finW
/-- With the checks of size, what the first hash covers, and the maps between keys and strings. -/
structure Job (cap : ℕ) (Wit : Type) extends Item cap where
  (ok : Prop) (seen : Stmt) (fill : Wit → Bits T) (read : Bits T → Wit)
def lookupJob (long knowledge : Bool) {n : ℕ} (s : (lookups long n).St) (ok : Prop) : Job cap (Keys2 long) :=
  { T := _, R := _, J := _, W := _, z := _, L := _, F := lookup long n knowledge, s, ok
    seen := val 0 ((lookup (cap := 0) long n knowledge).stmt s)
    fill k := (direct ..).fill (keys long) s fun _ => k.1
    read x := (Task.keys (keys long) x (), Task.keys (keys long) x ()) }
variable (h : ∀ long, Builds long) (D t c : ℕ)
/-- Direct proofs have at most D labels. The crate takes D = 2^16. The first hash covers the rows through a digest. -/
def job (long : Bool) : Claim → Job cap (Keys2 long)
  | .key p => lookupJob long true (n := 0) (p, nofun) True
  | .labels p l => lookupJob long false (p, l.get) (l.length ≤ D)
  | .rotation old new l =>
    let e := l.length.log2 - 15
    let s : Shard e := rotate old new (fun i => (l.map (·.1))[i.val]!) fun i => (l.map (·.2))[i.val]!
    { T := _, R := _, J := _, W := _, z := _, L := _, F := shard (h long) e, s
      ok := old.odd ≠ new.odd ∧ e ≤ 5 ∧ l.length = 2 ^ (15 + e)
      seen := .shard s.odd.pair s.even.pair 0 ((List.ofFn s.rows).flatMap fun y => le 40 (num320 y.1) ++ le 40 (num320 y.2))
      fill k := fun | .inl (b, a) => (keys long).fill (cond b s.even s.odd) (if b = old.odd then k.2 else k.1) a | .inr (a, _) => nomatch a
      read x := (Task.keys (keys long) x (!old.odd), Task.keys (keys long) x old.odd) }
/-- The hashes in a public key are those of its 56 bytes, as `readPub` computes them. -/
def hashed (p : Pub) : Run cap Bool := (fun p' => decide (p' = p)) <$> pub p.pair.1 p.c
/-- No string of a key is zero. This bars one value of the hash of a seed, where the garbled bits would show the masks. -/
def Live (s : Bool × Claim) : Prop := ∀ p ∈ s.2.says.pubs, ∀ k, (keys s.1).fill p k ≠ 0
/-- The verifier is that of the crate, and so is the prover for c = 2^32. A query stands for at most t guesses. -/
def system : System rel (Ans cap) Bytes (Σ long, Keys2 long) :=
  let A (s : Bool × Claim) := job (cap := cap) h D s.1 s.2
  { prove s w := if (A s).ok ∧ Live s then (pick s.1 w).elim (pure none) fun k => do
      let coins ← sample (unif (Fin 2048 → Word 128)); (A s).F.proveTo c (read coins) (A s).s ((A s).fill k) else pure none
    verify s π := do if (A s).ok ∧ (← s.2.says.pubs.allM hashed) then (A s).F.verify (A s).s π else pure false
    once := False
    same s s' := (A s).seen = (A s').seen ∧ (A s).F.layout = (A s').F.layout
    σ := List (Σ s, Option ((A s).F.fresh.Made ((A s).F.faker c)))
    start := []
    set l z := l.findSome? fun y => y.2.bind fun m => ((A y.1).F.faker c).install m.plan m.h z
    simulate s l := if (A s).ok ∧ Live s then do
      let m ← (A s).F.fresh.fake ((A s).F.faker c) ((A s).s, (A s).L.blank)
      pure (m.map fun m => (A s).F.encode (coins := 0) { m.π with }, ⟨s, m⟩ :: l) else pure (none, l)
    secret := id
    guess l z := (l.flatMap fun y => y.2.elim [] fun m =>
      (((A y.1).F.faker c).guess m.σ m.π m.note z).map fun x => (y.1, ⟨_, (A y.1).read x⟩)).take t
    extract Q s b := ((A s).F.decode b).bind fun π => (((A s).F.fresh.candidates ((A s).F.faker c) Q (A s).s { π with }).map
      fun y => ⟨_, (A s).read (y.2 ∘ .inr)⟩).find? (rel s) }
/-- All answers are uniform. -/
def law (cap : ℕ) (z : Pt) : PMF (Ans cap z) := unif _
/-- A bound on the calls of the verifier and of the simulator. -/
def most (D : ℕ) : ℕ := 2 ^ 17 + 2240 * D

/-! ## Claims -/
/-- **Theorem 1 on bytes.** Every accepted proof of any shape yields keys that open the public keys and meet the relation,
beside n simulated proofs and for m checks. The number of shapes is no factor. -/
def Extracts : Prop := ∀ cap h D t c, 384 ≤ cap → D ≤ 2 ^ 16 → (system (cap := cap) h D t c).Extracts (law cap) fun q n m =>
  let N : ℝ := q + (n + m) * most D; 3 * N / 2 ^ 128 + 7 * N ^ 2 / 2 ^ 256
/-- The coins are fresh, and the counts hold. -/
def Lawful : Prop := ∀ cap h D t c, ¬ (system (cap := cap) h D t c).once ∧
  (system (cap := cap) h D t c).Lawful t (c + most D) (most D) (most D)
/-- **Hiding on bytes.** The answers are as long as the longest tape. `stuck` is the chance that no counter passes. -/
def Hides : Prop := ∀ cap h D t c, 2 ^ 15 + 320 * D ≤ cap → 0 < t → c ≤ 2 ^ 32 → (system (cap := cap) h D t c).Hides (law cap) fun q n =>
  let N : ℝ := q + 2 * n * most D
  t * N / 2 ^ 128 + n.choose (t + 1) / (2 ^ 128) ^ t + n * ((lookup (cap := cap) false 0 true).faker c).stuck + N ^ 2 / 2 ^ 256
/-- With D = 2^16 the verifier is the crate's, after the check of the hashes in the keys, and on all tables so is the prover. -/
def Crate : Prop := ∀ cap h t long, let Γ := system (cap := cap) h (2 ^ 16) t (2 ^ 32)
  let after (l : List Pub) (p : Run cap Bool) : Run cap Bool := do if ← l.allM hashed then p else pure false
  (∀ p π, Γ.verify (long, .key p) π = after [p] (verifyKey long p π)) ∧
  (∀ p p' l π, Γ.verify (long, .rotation p p' l) π = after [p, p'] (verifyRotation (h long) p p' (l.map (·.1)) (l.map (·.2)) π)) ∧
  (∀ g p n x π, ∀ y ∈ val g (verifyLabels long p (n := n) x π), val g (hashed p) = true →
    val g (Γ.verify (long, .labels p (List.ofFn fun i => (val g (input (x i)), y i))) (π.drop (40 * n))) = true) ∧
  (∀ g b, ∀ p ∈ val g (readPub (cap := cap) b), val g (hashed p) = true) ∧
  let coins (p : (ℕ → Word 128) → Run cap (Option Bytes)) := do p (read (← sample (unif (Fin 2048 → Word 128))))
  (∀ g p k, Live (long, .key p) → fixed g (Γ.prove (long, .key p) ⟨long, k⟩) = fixed g (coins (proveKey (k.1, p)))) ∧
  (∀ g p k n x, n ≤ 2 ^ 16 → let l := List.ofFn fun i : Fin n => let u := val g (input (x i)); (u, (keys long).label k.1 p u)
    Live (long, .labels p l) → fixed g (coins (proveLabels (k.1, p) x)) =
      fixed g (Option.map ((l.flatMap fun a => le 40 (num320 a.2)) ++ ·) <$> Γ.prove (long, .labels p l) ⟨long, k⟩)) ∧
  ∀ g p p' l k, Live (long, .rotation p p' l) → (job (cap := cap) h 0 long (.rotation p p' l)).ok →
    fixed g (Γ.prove (long, .rotation p p' l) ⟨long, k⟩) =
      fixed g (coins (proveRotation (h long) (k.1, p) (k.2, p') (l.map (·.1)) (l.map (·.2))))
/-- The rotation in the other direction. -/
def Claim.back : Claim → Claim | rotation p p' l => rotation p' p (l.map Prod.swap) | c => c
/-- Among statements within the limits whose keys hold their hashes, only a rotation and its reverse count as the same. -/
def SameMeans : Prop := ∀ cap h D t c g s s',
  (∀ x ∈ [s, s'], (job (cap := cap) h D x.1 x.2).ok ∧ ∀ p ∈ x.2.says.pubs, val g (hashed (cap := cap) p) = true) →
  ((system (cap := cap) h D t c).same s s' ↔ s' = s ∨ s' = (s.1, s.2.back))
/-- On all tables, a proof that the prover returns for keys that hold their hashes is accepted. -/
def Complete : Prop := ∀ cap h D t c g s w π, let Γ := system (cap := cap) h D t c
  c ≤ 2 ^ 32 → rel s w → (∀ p ∈ s.2.says.pubs, val g (hashed p) = true) → some π ∈ (fixed g (Γ.prove s w)).support → val g (Γ.verify s π) = true
/-- From 2^20 counters on, the simulator gives up with a chance below 2^-160. -/
def GivesUp : Prop := ∀ cap c, 137 ≤ cap → 2 ^ 20 ≤ c → c ≤ 2 ^ 32 → ((lookup (cap := cap) false 0 true).faker c).stuck ≤ 1 / 2 ^ 160

/-! ## Theorem 2 and the audit -/
/-- The statements of a directory with keys of one size. A direct statement with no label is a proof of knowledge. -/
def sizeHom (long : Bool) : Hom (Alternating.labelling (S := Word 127) (Nets.E (long := long))).rel rel where
  f s := (long, match s with | .direct p [] => .key p | .direct p l => .labels p l | .rotate p p' l => .rotation p p' l)
  back s := if s.1 = long then some s.2.says else none
  wit _ w := ⟨long, w⟩
  fro _ w := (pick long w).getD (0, 0)
  back_f := by rintro (⟨_, _ | _⟩ | _) <;> exact if_pos rfl
  rel_wit := by rintro (⟨_, _ | _⟩ | _) w r <;> exact ⟨w, dif_pos rfl, r⟩
  rel_fro := by rintro (⟨_, _ | _⟩ | _) w ⟨k, e, r⟩ <;> rwa [show pick long w = some k from e]
/-- The terms for hiding in Theorem 2. -/
def hiding2 (cap c t D N q n : ℕ) : ℝ := let M : ℝ := q + n * c + 3 * n * most D
  2 * (N + 1) * (t * M / 2 ^ 128 + n.choose (t + 1) / (2 ^ 128) ^ t + n * ((lookup (cap := cap) false 0 true).faker c).stuck + M ^ 2 / 2 ^ 256)
/-- **Theorem 2 on bytes.** Proofs are those of the crate with c counters. The hashes of keys and inputs are oracles of their own. -/
def Theorem2 : Prop := ∀ (X : Type) cap h long (N : ℕ) [NeZero N] (D t c q n : ℕ) (cut : List (F320 × F320) → List (List (F320 × F320))),
  let L := Alternating.labelling (S := Word 127) (Nets.E (long := long))
  let Γ := (system (cap := cap) h D t c).comap (sizeHom long) id fun _ w => (pick long w).getD (0, 0)
  let W := Alternating.world (X := X) (S := Word 127) (F := F320) (law cap)
  ∀ A : Attacker _ X F320 F320 _ _ _ _ N, 2 ^ 15 + 320 * D ≤ cap → 0 < t → c ≤ 2 ^ 32 → (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  (∀ b, (run cut b A).Fits q n) →
  |W.Pr (L.real Γ (Prod.fst <$> run cut false A)) - W.Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
    hiding2 cap c t D N q n + 4 * N * (2 ^ (128 + 8 * long.toNat) / 2 ^ 320) + ∑ b, ∑ two, ∑ test, ∑ j : Fin N, |weakPrf W (fun k => Nets.E (long := long) k)
      (Alternating.reduction j (L.teller Γ id Says.pubs two test j ((fun r => r.1 ∧ (two → r.2 = some j)) <$> run cut b A)))|
/-- **The audit of section 2 on bytes,** against q queries and p proofs: one root gives one answer, and entries stay. Roots hash the
56 bytes of a public key, as a seed and an image. The verifier checks the hashes in a public key against the oracle. -/
def Audit : Prop := ∀ (G A N : Type) (R : G → Type) (H : Env G R) cap h long (D t c q p : ℕ) (T : Merkle.Tree (ℕ × ℕ) F320 A N),
  let L := Alternating.labelling (S := Word 127) (Nets.E (long := long))
  let Γ := (system (cap := cap) h D t c).comap (sizeHom long) id fun _ w => (pick long w).getD (0, 0)
  let W := rom H (law cap)
  let M : ℝ := q + p * most D
  let ε := 3 * M / 2 ^ 128 + 7 * M ^ 2 / 2 ^ 256
  384 ≤ cap → D ≤ 2 ^ 16 → (∀ B, Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B →
    Agreement.Published.twice L T Γ W B ≤ ε + W.Pr ((·.isSome) <$> Agreement.Published.twiceFinder L T Γ B)) ∧
  ∀ B, T.Apart → Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B →
    Agreement.Published.run L T Γ W B ≤ ε + W.Pr ((·.isSome) <$> Agreement.Published.runFinder L T Γ B)
end Vrf.Transparency.Bytes
