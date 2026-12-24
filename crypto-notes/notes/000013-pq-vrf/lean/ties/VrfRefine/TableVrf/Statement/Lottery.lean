import VrfRefine.TableVrf.Statement.Trees
/-! # The lottery of the crate is that of the model

The crate is handed the beacons of a run of epochs, and the model reads a beacon for each epoch. The claims hold for each β
that agrees with what the crate is handed. -/
namespace VrfRefine.TableVrf.Lottery
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open Common (Bytes)
def IsRate (r : terms.Rate) (ρ : Rate) : Prop := ρ.num = r.numerator.val ∧ ρ.den = r.denominator.val
def IsTerms (t : terms.Terms) (T : Terms) : Prop := T.slots = 2 ^ 20 ∧ T.window = t.shape.window_slots.val ∧
  T.epoch = t.shape.epoch_slots.val ∧ T.m = t.shape.positions.val ∧ 2 ^ T.h = t.shape.chains.val ∧ IsRate t.cap T.cap
/-- The constructors accept just the rates and terms of the model, and the constants are the first three rows of the table. -/
def Registers : Prop :=
  (∀ n d, terms.Rate.new n d ⦃ r => match r with
    | .Ok x => x = ⟨n, d⟩ ∧ ∃ ρ, IsRate x ρ
    | .Err e => e = .InvalidRate ∧ ¬ ∃ ρ, IsRate ⟨n, d⟩ ρ ⦄) ∧
  (∀ s c, terms.Terms.new s c ⦃ r => match r with
    | .Ok x => x = ⟨s, c⟩ ∧ ∃ T, IsTerms x T
    | .Err e => (∃ w, e = .InvalidTerms w) ∧ ¬ ∃ T, IsTerms ⟨s, c⟩ T ⦄) ∧
  terms.Terms.ONE_BEACON ⦃ t => IsTerms t oneBeacon ⦄ ∧ IsTerms terms.Terms.PER_SLOT_ONE_CHAIN oneChain ∧
  IsTerms terms.Terms.PER_SLOT_EIGHT_CHAINS eightChains

def Holds (B : draw.Beacons) (e : ℕ) : Prop := B.first_epoch.val ≤ e ∧ e < B.first_epoch.val + B.values.val.length
def Agrees (B : draw.Beacons) (β : Beacons) : Prop := ∀ e, Holds B e → β e = fixed 32 B.values.val[e - B.first_epoch.val]!.val
/-- B holds the beacons from the start of the window of slot c up to c. -/
def Covers (B : draw.Beacons) (T : Terms) (c : ℕ) : Prop := Holds B (c / T.window * T.window / T.epoch) ∧ Holds B (c / T.epoch)
def check [Ext] (t : terms.Terms) (a : Digest) (B : draw.Beacons) (r : terms.Rate) (pk : Slice U8) (c : U32) (π : Slice U8) :
    Result (Option Digest) :=
  given (verifier.PublicKey.from_bytes pk t a) fun k => given (types.Slot.new c) fun s => given (verifier.Ticket.from_bytes π t) fun p =>
    given (k.verify s r B p) fun y => types.Output.to_bytes y >>= fun b => ok (some b)
/-- The calls return the output that the model accepts, and nothing if it accepts none or a beacon is missing. -/
def Verifies : Prop := ∀ g (X : Ext), Computes g X → ∀ t T r ρ B β a, IsTerms t T → IsRate r ρ → Agrees B β → ∀ pk c π,
  check t a B r pk c π ⦃ v => ∀ y, v.map (fixed 32 ·.val) = some y ↔ Covers B T c.val ∧
    ∃ k p, ∃ h : c.val < T.slots, bytes pk.val = .ofFn k ∧ bytes π.val = wire p ∧
      T.verify (M := Id) (onDraws g) k (fixed 32 a.val) β ⟨c.val, h⟩ ρ p = some y ⦄
/-- The same on values, for a ticket that was parsed under any terms. The kind of error is not stated. -/
def VerifiesAny : Prop := ∀ g (X : Ext), Computes g X → ∀ (k : verifier.PublicKey) T r ρ B β, IsTerms k.terms T → IsRate r ρ →
  Agrees B β → ∀ (c : U32) (h : c.val < T.slots) p, k.verify c r B p ⦃ v => ∀ y, (∃ u, v = .Ok u ∧ full u = y) ↔ Covers B T c.val ∧
    T.verify (M := Id) (onDraws g) (full k.root) (fixed 32 k.account.val) β ⟨c.val, h⟩ ρ (Chain.proof p) = some y ⦄
def Parsers : Prop := ∀ b t,
  (∀ a, Parses (verifier.PublicKey.from_bytes b t a) b 32 fun k =>
    bytes b.val = .ofFn (full k.root) ∧ k.terms = t ∧ k.account = a ∧ k.to_bytes ⦃ y => y.val = b.val ⦄) ∧
  ∀ T, IsTerms t T → t.ticket_bytes ⦃ n => n.val = 32 * (1 + T.h) ⦄ ∧ Parses (verifier.Ticket.from_bytes b t) b (32 * (1 + T.h))
    fun p => bytes b.val = wire (Chain.proof p) ∧ verifier.Ticket.to_bytes p ⦃ y => y.val = b.val ⦄
/-- The small calls. Rates are equal as ratios. -/
def Reads : Prop := (∀ n v, draw.Beacons.starting_at n v = ok ⟨n, v⟩) ∧
  (∀ t, terms.Terms.impl.shape t = ok t.shape ∧ terms.Terms.impl.cap t = ok t.cap) ∧
  (∀ r r' ρ ρ', IsRate r ρ → IsRate r' ρ' →
    terms.Rate.Insts.CoreCmpPartialEqRate.eq r r' = ok (decide (ρ.num * ρ'.den = ρ'.num * ρ.den))) ∧
  ∀ k : verifier.PublicKey, k.to_bytes ⦃ y => bytes y.val = .ofFn (full k.root) ⦄
/-- The gaps, in integers alone: the owner's search in 256 bits, and the verifier's in 64. -/
def Gaps : Prop := ∀ t T, IsTerms t T → gap.Gaps.new t ⦃ G => ∀ y, fraction.Fraction.from_node y ⦃ u =>
  G.gap u ⦃ n => n.val = T.gap (full y) ⦄ ∧ G.gap_vartime u ⦃ n => n.val = T.gapQuick (full y) ⦄ ⦄ ⦄

/-- The candidate c is the model's c', and its claim at each rate is the model's claim for its slot. -/
def Claims (g : Bytes → Node) (T : Terms) (seed pk account : Node) (β : Beacons) (c : owner.Candidate) (c' : Candidate) : Prop :=
  owner.Candidate.impl.slot c ⦃ u => u.val = c'.slot ⦄ ∧ ∃ h : c'.slot < T.slots, ∀ r ρ, IsRate r ρ → c.claim r ⦃ v => match v with
    | .Err e => e = .RateAboveCap ∧ ¬ T.allows ρ
    | .Ok none => T.allows ρ ∧ T.claim (M := Id) (onDraws g) seed pk account β ⟨c'.slot, h⟩ ρ = none
    | .Ok (some (y, π)) => y = c.output ∧ full y = c'.output ∧ verifier.Ticket.to_bytes π ⦃ b => bytes b.val = wire (Chain.proof π) ⦄ ∧
        T.claim (M := Id) (onDraws g) seed pk account β ⟨c'.slot, h⟩ ρ = some (full y, Chain.proof π) ⦄
/-- At β is an invariant that pairs a key with a state s of the model's schedule under β. A seek may change the beacons. rest s lists the model's candidates from s to the end.
Each call of next_candidate takes the first of them, or stops where slots or beacons end and passes over none. -/
def Owns : Prop := ∀ g (X : Ext), Computes g X → ∀ t T, IsTerms t T → ∀ seed a : Digest,
  let s₀ := fixed 32 seed.val; let account := fixed 32 a.val
  let pk := ChainTree.key (M := Id) (onDraws g) T.shape s₀
  ∃ At : Beacons → owner.SecretKey → State → Prop,
    (types.Seed.from_bytes seed >>= (owner.SecretKey.generate · t a)) ⦃ k => ∀ β, At β k (T.start 0) ⦄ ∧ ∀ β k s, At β k s →
      let rest := T.schedule (M := Id) (T.outputs (M := Id) (onDraws g) s₀ pk) account β T.slots
      owner.SecretKey.impl.public_key k ⦃ u => full u.root = pk ∧ u.terms = t ∧ u.account = a ⦄ ∧
      (∀ c : U32, c.val < T.slots → k.seek_window c ⦃ k' => ∀ β', At β' k' (T.start (c.val / T.window)) ⦄) ∧
      ∀ B, Agrees B β → k.next_candidate B ⦃ v k' => ∃ s', At β k' s' ∧ match v with
        | .Err e => e = .MissingBeacon ∧ s' = s ∧ s.slot < T.slots ∧ s.slot / T.epoch < B.first_epoch.val
        | .Ok none => rest s = rest s' ∧ (s'.slot = T.slots ∨ B.first_epoch.val + B.values.val.length ≤ s'.slot / T.epoch)
        | .Ok (some c) => ∃ c', rest s = c' :: rest s' ∧ Holds B (c'.slot / T.epoch) ∧ Claims g T s₀ pk account β c c' ⦄
end VrfRefine.TableVrf.Lottery
