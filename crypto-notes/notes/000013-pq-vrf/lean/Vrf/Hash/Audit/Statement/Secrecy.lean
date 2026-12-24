import Vrf.Hash.Audit.Statement.Scheme
import Vrf.Hash.Secrecy.Statement
/-! # Pseudorandomness of the audited table and the audited chain tree

The attacker sees the heads, as the registrar does. The narrow tree is a family of public hashes, numbered by addresses. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
variable {X Salt Msg T : Type} {k : Kind} (e : Pt k Salt Msg ↪ X) (draw : k.Heads → Prog X (Nodes X) Salt)
  (pick : T → Salt × Half → Salt × Half)
/-- The scheme with the heads beside the key. An input has a tag t, and pick t replaces the salt and the root of the key. -/
@[reducible] def published : Scheme X (Nodes X) :=
  { scheme e draw with
    PK := k.Key Salt × k.Heads, In := T × k.Pos × Msg, keygen := (fun y => ((y.1, y.2.2), y.2)) <$> (scheme e draw).keygen,
    eval := fun pk s x => (scheme e draw).eval (pk.1.1, pick x.1 pk.1.2) s x.2,
    prove := fun pk s x => (scheme e draw).prove pk.1 s x.2,
    verify := fun pk x => (scheme e draw).verify (pk.1.1, pick x.1 pk.1.2) x.2 }
/-- n owners. A proof shows its position and the earlier ones of its chain, on all messages and tags. -/
abbrev crowd (n : ℕ) (corrupt : Bool) := (published e draw pick).system
  { n, shows := fun x y => y.2.1.1 = x.2.1.1 ∧ y.2.1.2 ≤ x.2.1.2, corrupt }

namespace Secret
/-- One owner's values. link c 0 is a head, and narrow 0 is not used. -/
inductive Name (k : Kind) | seed | own | audit | link (c : Fin (2 ^ k.h)) (j : Fin (k.L + 1)) | narrow (a : Fin (2 * 2 ^ k.h))
instance : Fintype (Name k) := Fintype.ofSurjective
  (fun x : Fin 3 ⊕ Fin (2 ^ k.h) × Fin (k.L + 1) ⊕ Fin (2 * 2 ^ k.h) =>
    x.elim ![.seed, .own, .audit] (Sum.elim (fun y => .link y.1 y.2) .narrow))
  fun | .seed => ⟨.inl 0, rfl⟩ | .own => ⟨.inl 1, rfl⟩ | .audit => ⟨.inl 2, rfl⟩ | .link c j => ⟨.inr (.inl (c, j)), rfl⟩
      | .narrow a => ⟨.inr (.inr a), rfl⟩
abbrev at' (k : Kind) (a : ℕ) : Name k := .narrow (Fin.ofNat _ a)
theorem size_le (k : Kind) : k.size ≤ 32 := by cases k <;> simp [Kind.size]
/-- The point that leads one step towards the head of chain c. -/
def down : {k : Kind} → Str k.own → Fin (2 ^ k.h) → Node → Pt k Salt Msg
  | .table .., ρ, c, x => .wide (.leaf ρ (ix c) (cut 16 x))
  | .chains .., _, _, x => .wide (.step x)
variable (σ : Node → Salt) (v : Name k → Node)
def own : Str k.own := cut k.own (v .own) k.own_le
def heads : k.Heads := fun c => v (.link c 0)
def key : k.Key Salt := (own v, σ (v .audit), cut 16 (v (at' k 1)))
def shown (p : k.Pos) : Str k.size := cut k.size (v (.link p.1 p.2.succ)) (size_le k)
def children (a : ℕ) : Half × Half := (cut 16 (v (at' k (2 * a))), cut 16 (v (at' k (2 * a + 1))))
def proof (p : k.Pos) : k.Proof := (shown v p, (List.range k.h).map fun l => cut 16 (v (at' k (2 ^ (k.h - l) + ((p.1 / 2 ^ l) ^^^ 1)))))
def point : Name k → Pt k Salt Msg
  | .seed => .heads 0
  | .own => .wide (.salt (v .seed))
  | .audit => .heads (heads v)
  | .link c j => if h : j.1 < k.L then down (own v) c (v (.link c ⟨j + 1, by omega⟩)) else .wide (.secret (v .seed) (ix c))
  | .narrow a => .narrow (σ (v .audit)) (ix a) (if a.1 < 2 ^ k.h then join (children v a) else heads v (Fin.ofNat _ (a - 2 ^ k.h)))
def ins : Name k → Set (Name k)
  | .seed => ∅
  | .own => {.seed}
  | .audit => Set.range (.link · 0)
  | .link c j => if h : j.1 < k.L then {.own, .link c ⟨j + 1, by omega⟩} else {.seed}
  | .narrow a => if a.1 < 2 ^ k.h then {.audit, at' k (2 * a), at' k (2 * a + 1)} else {.audit, .link (Fin.ofNat _ (a - 2 ^ k.h)) 0}
/-- The salt of the audit is σ of a value, which is the hash of the heads or a draw. Salts, heads and narrow nodes count as known
from the start. All values differ, and so do the owners' salts of tables and their inputs at each inner address. -/
def family (hashed : Bool) (n : ℕ) : Family X (Fin n × Name k) (Fin n × T × k.Pos × Msg) Node where
  hashed | (_, .seed) => False | (_, .audit) => hashed | (_, .narrow a) => a.1 ≠ 0 | _ => True
  rank | (_, .seed) => 0 | (_, .own) => 1 | (_, .link _ j) => 2 + (k.L - j) | (_, .audit) => 3 + k.L
       | (_, .narrow a) => 4 + k.L + (2 * 2 ^ k.h - a)
  ins | .inl (u, a) => (u, ·) '' ins a
      | .inr (u, _, p, _) => (u, ·) '' {.own, .audit, at' k 1, .link p.1 p.2.succ}
  point | .inl (u, a), v => e (point σ (fun b => v (u, b)) a)
        | .inr (u, t, p, m), v => let w b := v (u, b)
          e (.wide (.output (own w, pick t (key σ w).2) (ix p.1) (ix (p.2 + 1)) (shown w p) m))
  pub := {i | i.2 = .own ∨ i.2 = .audit ∨ (∃ c, i.2 = .link c 0) ∨ ∃ a, i.2 = .narrow a}
  good v := Function.Injective v ∧ (k.own ≠ 0 → Function.Injective fun u => own fun b => v (u, b)) ∧
    ∀ a < 2 ^ k.h, Function.Injective fun u => children (fun b => v (u, b)) a
/-- A proof shows one secret, and a corruption the seed. -/
def layout (hashed : Bool) (n : ℕ) (corrupt : Bool) : Layout (crowd e draw pick n corrupt) (Fin n × Name k) where
  F := family e pick σ hashed n
  out := Equiv.refl _
  pub v u := (key σ fun b => v (u, b), heads fun b => v (u, b))
  state v _ u := let s := (v (u, .seed), heads fun b => v (u, b)); (s, s)
  shown l := {i | (∃ x : T × k.Pos × Msg, (.prove i.1 x (), true) ∈ l ∧ i.2 = .link x.2.1.1 x.2.1.2.succ) ∨
    ((.corrupt i.1, true) ∈ l ∧ i.2 = .seed)}
  defined _ _ := true
  agrees _ | .prove .. => true | .corrupt _ => corrupt
  ans _ | .prove u x _, v => (some (proof (fun b => v (u, b)) x.2.1), ())
        | .corrupt u, v => if corrupt then some (v (u, .seed), heads fun b => v (u, b)) else none
  keeps _ | .prove .., _ => rfl | .corrupt _, _ => by cases corrupt <;> rfl
  blind := inferInstanceAs (IsEmpty Empty)
end Secret

/-- The chance that a point holds an unknown secret. -/
def Kind.Hides (k : Kind) (n : ℕ) (δ : ℝ) : Prop := match k with
  | .table .. => n ≤ 2 ^ 128 ∧ δ = 1 / 2 ^ 128 | .chains s _ => n * 2 ^ s.h * s.L / 2 ^ 256 ≤ δ
/-- The chance that values coincide. The second term pays for two tables with one salt of their own. -/
def Kind.meets (k : Kind) (n : ℕ) : ℝ := (n * (2 ^ k.h * (k.L + 3) + 4)) ^ 2 / 2 ^ 257 + if k.own = 0 then 0 else (n : ℝ) ^ 2 / 2 ^ 129
/-- A claim P on the simulator for the drawn salt and for the hashed salt, where tags name different keys. -/
def BothSalts (k : Kind) (n : ℕ) (P : ∀ {X : Type} {S : System X (Nodes X)} [Fintype S.Out] [Nonempty S.Out], S.Sim → Prop) : Prop :=
  ∀ (X Msg T : Type) corrupt,
    (∀ (e : Pt k Half Msg ↪ X) (pick : T → Half × Half → _), (∀ r, Function.Injective (pick · r)) →
      P (Secret.layout e (fun _ => sample (unif Half)) pick (cut 16 ·) false n corrupt).sim) ∧
    ∀ (e : Pt k Node Msg ↪ X) (pick : T → Node × Half → _), (∀ r, Function.Injective (pick · r)) →
      P (Secret.layout e (fun v => oracle e (.heads v)) pick id true n corrupt).sim
/-- **Pseudorandomness.** With one tag and pick = id this is the scheme itself. With the tags Salt × Half and pick t = t, the
attacker names the salt and the root of each output, as a corrupt registrar could. -/
def Secrecy : Prop := ∀ k n δ, k.Hides n δ → BothSalts k n (Secrecy.Secret · δ (k.meets n))
/-- q/2^128 and 2q/2^64 at 2^20 slots, for up to 2^40 keys. -/
def SecrecyPage : Prop := ∀ n ≤ 2 ^ 40, BothSalts (.table 20 (by decide)) n (Secrecy.Figures · (n ^ 2 / 2 ^ 128)) ∧
  BothSalts (.chains ⟨10, 1024, by decide, by decide⟩ (by decide)) n (Secrecy.Figures · (1 / 2 ^ 135))
end Vrf.Hash.Audit
