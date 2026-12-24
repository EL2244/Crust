import VrfRefine.AsconRing.Statement
import VrfRefine.AsconRing.Statement.Wire
import Vrf.Ring.Statement.SharedAscon
import Vrf.Ring.Statement.Figures
/-! # The games of Vrf.Core.Ring, played with the crate

At fixed tables the members and the verifier run the translated calls on bytes, in one suite, over any outside calls that compute
the tables. The attacker calls the tables as oracles. A game in the random oracle model is the mean of these games. -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Result Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core Common MeasureTheory
open Vrf.Vole (val)

/-! ## The model -/
abbrev design := setup.coded lanes In Bytes .none
/-- The last place that holds v. -/
def last {V : Type} {N : ℕ} [NeZero N] (g : Fin N → V) (v : V) : Fin N := (Finset.univ.filter (g · = v)).sup id
theorem spelled_eq {O V N l g} (e : (Vrf.Ring.table O V N).spelled l = some g) : List.ofFn (n := N) g = l := by
  unfold Members.spelled at e; split at e <;> cases e
  exact (‹∃ _, _›).choose_spec
theorem at_last {V : Type} {N : ℕ} [NeZero N] {g : Fin N → V} {v} (m : v ∈ List.ofFn g) : g (last g v) = v := by
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' ..).1 m
  obtain ⟨j, a, b⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter (g · = g i)) ⟨i, by simp⟩ id
  rw [last, b]; simpa using a
/-- Rings are the lists of N keys, and a member proves for the last place that holds its key. -/
def lastPlace (S : Setup) [NeZero S.N] (ℓ X M) [Fintype X] (O) : (S.coded ℓ X M O).Listed where
  ring := (Vrf.Ring.table _ Block S.N).spelled
  keys _ _ e _ := spelled_eq e ▸ Iff.rfl
  path l v := .pure (((Vrf.Ring.table O Block S.N).spelled l).elim (0 : Fin S.N) (last (N := S.N) · v))
  finds _ _ _ _ e m := by erw [e]; exact at_last (spelled_eq e ▸ m)
abbrev rings : design.Listed := lastPlace setup lanes In Bytes .none
abbrev model := rings.vrf Out
abbrev Hashes := design.Hashes Out
/-- The tables that the model's oracles give. -/
def tables (g : (z : _) → Hashes z) : Tables :=
  ⟨fun a => g (.inl (.inl (.inl a))), fun z => val (fun y => g (.inl (.inr y))) ((setup.digests lanes In Bytes).run z),
    fun x v => g (.inr (x, v))⟩
def empty : Slice U8 := .new _
/-- The string that parses to d. -/
def encode (d : Block × Vrf.Vole.Proof W.ops × BitVec 7) : Slice U8 :=
  if h : ∃ b : Slice U8, decode (bytes b.val) = some d then h.choose else empty
/-- Keys have 40 and 20 bytes. The spare bits of a proof are found by running the verifier's hashes. -/
def strings : Wire model where
  PK := Fin 40 → Fin 256
  SK := Fin 20 → Fin 256
  In := Slice U8
  Msg := Slice U8
  Proof := Slice U8
  pk k := block (Code.number (.ofFn k)) 0
  sk s := keyAt (Code.number (.ofFn s)) 0
  inp := input
  msg m := bytes m.val
  read b := (decode (bytes b.val)).map fun d => (d.1, d.2.1)
  write l x m π := match rings.ring l, π with
    | some g, some (v, π) => up do
      let c ← up (design.inst ⟨g, x, m, v⟩).prog
      (fun e => encode (v, π, .ofNat 7 e)) <$> Vrf.Nizk.own (setup.tag lanes In Bytes .none (⟨g, x, m, v⟩, c) π)
    | _, _ => pure empty

/-! ## The code -/
/-- What a call returns, or nothing if it fails. -/
def got {α : Type} (c : Result α) : Option α := if h : ∃ a, c = ok a then some h.choose else none
def unwrap {α : Type} : core.result.Result α error.Error → Option α | .Ok a => some a | .Err _ => none
section
variable (X : Ext) (u : params.Suite)
def secret (s : strings.SK) : Result keys.SecretKey := keys.SecretKey.from_bytes (arr 20#usize s)
/-- The keys are parsed, the ring is loaded, and k runs on the statement. -/
def onRing {α : Type} (l : List strings.PK) (x m : Slice U8) (k : proof.Statement → Result (core.result.Result α error.Error)) :
    Option α := (got do
  let v ← l.mapM fun b => keys.PublicKey.from_bytes (arr 40#usize b)
  let s ← (if h : v.length ≤ Usize.max then ok (.from v h) else fail .panic)
  let r ← ring.Ring.new s
  match r with
  | .Ok r => k ⟨u, r, x, m⟩
  | .Err e => ok (.Err e)).bind unwrap
/-- Keys and coins are uniform bytes. A prover that returns an error hands out the empty string, and the games count the
request as carried out, as for the model. -/
def code : strings.Code where
  keygen := (unif (Fin 20 → Fin 256)).map fun s =>
    (((got do let k ← secret s; let p ← k.public_key; keys.PublicKey.to_bytes p).map fun b => Rust.fixed 40 b.val).getD 0, s)
  eval s x := (got do let k ← secret s; k.evaluate x).map out
  prove s l x m _ := (unif (Fin 60 → Fin 256)).map fun c => (some
    ((onRing X u l x m fun t => do let k ← secret s; proveBytes k t (arr 60#usize c)).elim empty (·.to_slice)), ())
  verify l x m π := (onRing X u l x m (verifyBytes · π)).map out
end
/-- The calls that the model counts for one verification. -/
def nv : ℕ := 90752
/-- **At all tables of the model's oracles,** an attacker on the crate is one on the model. Strings name keys one to one. -/
def Plays : Prop := strings.pk.Bijective ∧ strings.sk.Bijective ∧ strings.Lifts (nv + 18) ∧
  ∀ g X u, Computes X u (tables g) → strings.Carries (code X u) (.fixed g)
/-- **At all tables,** a proof that the prover returns is accepted, with the output of its key. -/
def Accepts : Prop := ∀ (X : Ext) u T k s R c, k.k3.val < 2 ^ 32 → s.suite = u → Computes X u T → Loaded X s.ring R →
  proveBytes k s c ⦃ r => ∀ b, r = .Ok b → keys.SecretKey.evaluate k s.input ⦃ y => verifyBytes s b.to_slice = ok (.Ok y) ⦄ ⦄

/-! ## Random oracles at the crate's own hash calls -/
variable (ω : setup.Outputs lanes In Bytes)
abbrev Calls := (setup.called lanes In Bytes .none ω).Hashes Out
abbrev blocks := setup.blocks lanes In Bytes ω
/-- An oracle of the model, from the crate's calls. -/
def run : (z : _) → Prog _ (Calls ω) (Hashes z)
  | .inl (.inl z) => call (R := Calls ω) (.inl (.inl z))
  | .inl (.inr z) => up (Vrf.Nizk.own ((blocks ω).run z))
  | .inr a => call (R := Calls ω) (.inr a)
/-- A call of the crate, from the model's oracles and private ones for the bits that the model does not read. -/
def back : (y : _) → Prog _ (Two Hashes (blocks ω).E) (Calls ω y)
  | .inl (.inl z) => up (call (R := Hashes) (.inl (.inl z)))
  | .inl (.inr y) => (blocks ω).backBy (fun z => call (R := Hashes) (.inl (.inr z))) y
  | .inr a => up (call (R := Hashes) (.inr a))
variable {ω} {α β C : Type} {RC : C → Type}
def turned (A : Unit → Prog _ (Calls ω) α) : Unit → Prog _ Hashes α := fun _ => (blocks ω).spare ((A ()).via (back ω))
def turn (p : Prog _ (Two (Calls ω) RC) α) : Prog _ (Two Hashes RC) α := (blocks ω).spare <| p.via fun
  | .inl y => (back ω y).via fun | .inl z => up (up (call z)) | .inr b => call (R := Two (Two Hashes RC) (blocks ω).E) (.inr b)
  | .inr c => up (call (R := Two Hashes RC) (.inr c))
/-- The attacker on the model's members. -/
def carried {n : ℕ} (f : α → β) (A : strings.Player (Calls ω) n α) : (model.system n false).Player β :=
  (strings.relay n false f).run fun pk => turn (A pk)
variable (ω)
instance (y) : MeasurableSpace (Calls ω y) := ⊤
instance (y) : Fintype (Calls ω y) := by rcases y with ((_ | e) | _) | _ <;> infer_instance
instance (y) : Nonempty (Calls ω y) := by rcases y with ((_ | e) | _) | _ <;> infer_instance
/-- All answers are uniform and independent. -/
def uniform : Measure ((y : _) → Calls ω y) := .infinitePi fun y => (unif (Calls ω y)).toMeasure
variable {ω}
/-- The mean of f is at most b: a function above f has such a mean. -/
def Below (f : ((y : _) → Calls ω y) → ℝ) (b : ℝ) : Prop := ∃ h, f ≤ h ∧ Integrable h (uniform ω) ∧ ∫ t, h t ∂uniform ω ≤ b
/-- At most a calls of the hash to points, h of the proof system's hashes, q of the outer hash, and n claims or requests. -/
def Owns (A : Unit → Prog _ (Calls ω) (List strings.Claim)) (a h q n : ℕ) : Prop :=
  (A ()).Calls (· matches .inl (.inl _)) a ∧ (A ()).Calls (· matches .inl (.inr _)) h ∧ (A ()).Calls second q ∧ Short n A
def Asks {I : Type} (A : I → Prog _ (Two (Calls ω) RC) α) (a h q n : ℕ) : Prop := ∀ i,
  (A i).Calls (· matches .inl (.inl (.inl _))) a ∧ (A i).Calls (· matches .inl (.inl (.inr _))) h ∧
  (A i).Calls (· matches .inl (.inr _)) q ∧ (A i).Calls second n
variable (ω)
/-- The true output of the model. -/
def truth : Truth _ (Calls ω) strings.PK strings.In Out :=
  let T := strings.truth (design.truth Out fun _ _ _ => trivial)
  ⟨fun k x => (T.at' k x).via (run ω), fun k x => Hop.noDraw_via (T.plain k x) fun
    | .inl (.inl _) | .inr _ => fun _ => trivial
    | .inl (.inr _) => Hop.noDraw_via (Hop.noDraw_via (Hop.noDraw_map _ (Hop.noDraw_each fun _ _ => trivial)) fun _ _ => trivial)
        fun _ _ => trivial⟩
/-- F gives outside calls for all tables. -/
def Family (u : params.Suite) (F : ((y : _) → Calls ω y) → Ext) : Prop :=
  ∀ t, Computes (F t) u (tables fun z => val t (run ω z))
def ext (N : ℝ) : ℝ := extErr N + N ^ 2 / 2 ^ 256
def zk (h n : ℝ) : ℝ := zkErr h n (h + 2 * n * nv) + 2 * (h + 2 * n * nv) ^ 2 / 2 ^ 256 + n / 2 ^ 1000

/-- **Any key.** What is left are the assumptions on Ascon's mode, at named programs. Each hash call counts twice. -/
def AnyKey : Prop := ∀ ω u F, Family ω u F → let S t := (code (F t) u).ring (Calls ω)
  (∀ A a h q n, Owns A a h q n → let A' := strings.claims (turned A); let B := rings.toOwner A'
    rings.Owns A' (fun _ => true) a (2 * h) q n ∧
    Below (fun t => (S t).wrong (.fixed t) (truth ω) A)
      (ext (2 * h + n * nv) + com (anyLabeller design.F) (design.comR (.pure ()) B)) ∧
    Below (fun t => (S t).exceeds (.fixed t) A) (ext (2 * h + n * nv) + coll design.F (design.collR (.pure ()) B))) ∧
  ∀ (T : Slice U8 → Set Out) (p : ℝ) (A : Unit → Prog _ _ strings.Claim) (q : ℕ), (∀ x, mass (unif Out) (T x) ≤ p) →
    (A ()).Calls second q → Below (fun t => (S t).hits (.fixed t) T A) ((q + 1) * p)
/-- The crate's calls, for owners. Their spare bits play no part in the bound. -/
abbrev owned := design.recut (blocks ω) fun _ _ => pure ()
def sub (d : strings.Claim) : Option (owned ω).Sub := (rings.sub (strings.claim d)).map fun u => ⟨u.ring, u.x, u.m, u.v, u.π, ()⟩
/-- An owner's calls go to the oracles, and the events are written down. -/
def logged {O K X M V Y B} (S : Vrf.Ring.Scheme O K X M V) (β : PMF B) : (c : Scheme.Act O.Z S.Z X V) → List (Event X V Y B) →
    Prog _ (S.Hashes Y) (Scheme.Act.Reply S Y B c × List (Event X V Y B))
  | .world z, e => (·, e) <$> call (R := S.Hashes Y) (.inl (.inl z))
  | .hash z, e => (·, e) <$> call (R := S.Hashes Y) (.inl (.inr z))
  | .out x v, e => (fun y => (y, .tried x y :: e)) <$> S.out (x, v)
  | .show k, e => pure ((), .shown k :: e)
  | .coin, e => (fun b => (b, .coin b :: e)) <$> sample β
variable {ω} in
/-- The owner's game of the model, where the code c accepts the outputs. The keys and values of claims that parse are announced. -/
def reaches {B} (c : strings.Code) (t : (y : _) → Calls ω y) (β : PMF B) (Φ : Goal In Block Out B)
    (A : (owned ω).Owns Out B (List strings.Claim)) : ℝ := (Env.fixed t).Pr <|
  (fun r => Φ r.2 (r.1.filterMap fun d => (c.verify d.1 d.2.1 d.2.2.1 d.2.2.2).map (⟨d.1.map strings.pk, input d.2.1, ·⟩))) <$>
    (do let l ← A; let _ ← forEach (l.filterMap (sub ω)) (owned ω).announce; pure l).serve (logged (owned ω) β) []
/-- **Bias.** For each goal that more outputs do not spoil, an owner does no better than the named player of the trial game. -/
def Unbiased : Prop := ∀ ω u F, Family ω u F → ∀ (B : Type) (β : PMF B) (A : (owned ω).Owns Out B (List strings.Claim)) a h q s n,
  let A' : (owned ω).Owner Out B := show Prog _ _ _ from List.filterMap (sub ω) <$> A; let A'' := design.recutOwner _ _ A'
  A'.Fits (fun _ => true) a h q s n 1024 → A''.Fits (fun _ => true) a (2 * h) q s n 1024 ∧ ∀ (L : Labeller design.F) Φ, Φ.Grows →
    Below (fun t => reaches (code (F t) u) t β Φ A)
      (trial β Φ (design.player L A'') + ext (2 * h + n * nv) + com L (design.comR β A''))
/-- **Honest members.** The reduction also finds the spare bits of each proof, with nv + 16 hash calls and two points. -/
def Honest : Prop := ∀ ω u F, Family ω u F → ∀ U a h q n : ℕ,
  let S t := (code (F t) u).ring (Calls ω); let G t := (S t).system U false; let h' : ℝ := 2 * h + (nv + 16) * n
  let forge (B : design.Forger U Out) := zk (h' + nv + 16) n + ext (h' + (n + 1) * nv) + coll design.F (design.forgeColl B)
    + prf design.F (design.forgePrf B) + (q + n + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160
  (∀ (α β : Type) (f : α → β) (A : strings.Player (Calls ω) U α), Asks A a h q n →
    rings.Plays (carried f A) (fun _ => true) (a + 2 * n) (2 * h + (nv + 16) * n) q n) ∧
  (∀ A : strings.Player (Calls ω) U (strings.Request U), Asks A a h q n → (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) →
    Below (fun t => (G t).chance (.fixed t) (S t).gaps A) (1 / 2 ^ 744)) ∧
  (n ≤ 2 ^ 94 →
    (∀ d (A : strings.Player (Calls ω) U strings.Claim), Asks A a h q n →
      Below (fun t => (G t).chance (.fixed t) (S t).forges A) (forge (rings.toForger d (carried strings.claim A)))) ∧
    ∀ d (A : strings.Player (Calls ω) U (Fin U × Slice U8 × strings.Claim)), Asks A a h q n → let A' := carried strings.frame A
      Below (fun t => (G t).chance (.fixed t) (S t).frames A)
        (forge (rings.toFramer d A') + coll design.F (rings.pairR A') + (q + n + 2) ^ 2 / 2 ^ 257 + U ^ 2 / 2 ^ 160))
/-- **Secrecy with anonymity,** then left-or-right anonymity and pseudorandomness. The ideal game answers the crate's calls from
the simulator's oracles. It and the named players read the types of c alone. -/
def Secret : Prop := ∀ ω u F, Family ω u F → ∀ U a h q n : ℕ, n ≤ 2 ^ 94 →
  let S t := (code (F t) u).ring (Calls ω)
  let ε (A : strings.Player (Calls ω) U Prop) := let B := rings.toValues (carried id A)
    zk (2 * h + (nv + 16) * n) n + max (prf design.F (design.prfR B)) (prf design.F (design.prfR (design.flip B)))
      + U / 2 ^ 160 + (q + n) * U / 2 ^ 320 + n * U / 2 ^ 256
  (∀ c A, Asks A a h q n → let f t := ((S t).system U false).real (.fixed t) A
    Integrable f (uniform ω) ∧ |∫ t, f t ∂uniform ω - (design.hashes Out).Pr
      (((strings.blind (rings.blind Out U) c).game (unif Out)).run (fun pk => turn (A pk)) ())| ≤ ε A) ∧
  (∀ (c : strings.Code) A, Asks A a h q n → let f t := (S t).anonymous U (.fixed t) A; let side b := ((c.ring (Calls ω)).side U b).run A
    (∀ b, Asks (side b) a h q n) ∧ Integrable f (uniform ω) ∧ |∫ t, f t ∂uniform ω| ≤ ε (side true) + ε (side false)) ∧
  ∀ (c : strings.Code) A, Asks A a h q n → let f t := ((S t).system U false).pseudorandom (.fixed t) (fun _ => unif Out) A
    let world b := (((c.ring (Calls ω)).system U false).answers (fun _ => unif Out) b).run A
    (∀ b, Asks (world b) a h q n) ∧ Integrable f (uniform ω) ∧ |∫ t, f t ∂uniform ω| ≤ ε (world true) + ε (world false)
/-- **The terms in numbers:** under any key, for forgeries, and for secrecy. -/
def Figures : Prop := nv = setup.nv In Bytes ∧ ∀ h n : ℕ, let h' : ℝ := 2 * h + (nv + 16) * n
  let any := ext (2 * h + n * nv); let forge := zk (h' + nv + 16) n + ext (h' + (n + 1) * nv)
  any ≤ figure 3 8 (2 * h) n ∧ forge ≤ figure 8 14 (2 * h) (n + 1) ∧ zk h' n ≤ figure 5 6 (2 * h) n ∧
  (h ≤ 2 ^ 100 → n ≤ 2 ^ 94 → ∀ e ∈ [any, forge, zk h' n], e ≤ 1 / 2 ^ 11) ∧
  (h ≤ 2 ^ 80 → n ≤ 2 ^ 64 → ∀ e ∈ [any, forge, zk h' n], e ≤ 1 / 2 ^ 41)
end VrfRefine.AsconRing
