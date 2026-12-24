import LatticeNode.Main
/-! Theorem A down to the transaction and the keys: the sighash binds the body, a digest binds its key,
and the threshold counts keys. Also Theorem S' (total supply). -/
namespace LatticeNode
open Finset
variable {F W : Type} [Field F] {E : Env F} {C : Hist F}

/-- The effecting data under a sighash: the public balance, the list of descriptors, and the rest
(delivery slots, transparent data, branch id). -/
structure Body (F W : Type) where
  vbal : Int
  L : List F
  rest : W

/-- The sighash function, with no collision among the bodies that the run hashes. -/
structure Sighash (F W : Type) where
  B2 : Body F W → F
  Q : Body F W → Prop
  nocoll : ∀ β β', Q β → Q β' → B2 β = B2 β' → β = β'

def Bun.body (b : Bun F) (rest : W) : Body F W := ⟨b.vbal, (List.range (b.n + 1)).map b.L, rest⟩

/-- Validators compute each version's sighash from its body. -/
def Ledger.Bound (Λ : Ledger E C) (S : Sighash F W) (rest : Nat → W) : Prop :=
  ∀ k, k < Λ.N → (Λ.B k).mint = false →
    S.Q ((Λ.B k).body (rest k)) ∧ S.B2 ((Λ.B k).body (rest k)) = (Λ.B k).m

/-- What a device holds when it signs: a body, a mask, and an opening for each position of the mask. -/
structure Screen (F W : Type) where
  body : Body F W
  mask : Finset Nat
  (com flo : F)
  opn : Nat → Opn F

/-- The device recomputed the sighash, the message and every descriptor of the mask. -/
def Screen.Signs (E : Env F) (S : Sighash F W) (σ : Screen F W) (msg : F) : Prop :=
  S.Q σ.body ∧ σ.mask ⊆ range 250 ∧ E.Hs .msg [S.B2 σ.body, (maskOf σ.mask : F), σ.com, σ.flo] msg ∧
  ∀ i ∈ σ.mask, E.Opens (σ.body.L.getD i 0) (σ.opn i)

/-- An honest t-of-n account over public keys pk 0 .. pk (n-1), written as lists of words.
Ver key msg says that a witness of the run holds a valid signature of msg under the public key. -/
structure Account (E : Env F) (S : Sighash F W) (ak : F) where
  (alg : F)
  (t n : Nat)
  pk : Nat → List F
  kd : Nat → F
  pol : E.Pol ak alg t n kd
  digest : ∀ j, j < n → E.Hs .kd (pk j) (kd j)
  distinct : ∀ i j, i < n → j < n → pk i = pk j → i = j
  Ver : List F → F → Prop
  /-- the signature step opens the digest and verifies under the opened key -/
  step : ∀ d msg, E.Sig alg d ak msg → ∃ key, E.Hs .kd key d ∧ Ver key msg
  leaked : Finset (List F)
  few : leaked.card < t
  shown : List F → Screen F W → Prop
  /-- no forgery: a valid signature under a member's key that is not leaked comes from its device -/
  euf : ∀ j msg, j < n → pk j ∉ leaked → Ver (pk j) msg → ∃ σ, shown (pk j) σ ∧ σ.Signs E S msg

/-- Some member whose key is not leaked signed a screen that holds the body β, a mask with position i, and
the opening o of the descriptor there. -/
def Account.Saw {S : Sighash F W} {ak : F} (a : Account E S ak) (β : Body F W) (i : Nat) (o : Opn F) : Prop :=
  ∃ j σ msg, j < a.n ∧ a.pk j ∉ a.leaked ∧ a.shown (a.pk j) σ ∧ σ.Signs E S msg ∧ a.Ver (a.pk j) msg ∧
    σ.body = β ∧ i ∈ σ.mask ∧ σ.opn i = o

variable (Λ : Ledger E C) {S : Sighash F W} {rest : Nat → W} {ak : F}

theorem Ledger.quorum_saw (hB : Λ.Bound S rest) (a : Account E S ak) {k i o} (hk : k < Λ.N)
    (hm : (Λ.B k).mint = false) (hi : i ≤ (Λ.B k).n) (ho : E.Opens ((Λ.B k).L i) o)
    (hq : Λ.Quorum ak k i) : a.Saw ((Λ.B k).body (rest k)) i o := by
  classical
  let bad := (range a.n).filter (fun j => a.pk j ∈ a.leaked)
  have hb : bad.card < a.t := by
    refine lt_of_le_of_lt (card_le_card_of_injOn a.pk (fun j hj => ?_) (fun x hx y hy e => ?_)) a.few
    · exact (mem_filter.1 hj).2
    · exact a.distinct x y (mem_range.1 (mem_filter.1 hx).1) (mem_range.1 (mem_filter.1 hy).1) e
  have good : ∀ j, j < a.n → j ∉ bad → a.pk j ∉ a.leaked :=
    fun j hj hn h => hn (mem_filter.2 ⟨mem_range.2 hj, h⟩)
  obtain ⟨j, s, h1, h2, h3, σ, msg, h4, h5, hv, h6, rfl⟩ := Λ.quorum_screen hk a.pol bad hb
    (fun j m s => ∃ σ msg, a.shown (a.pk j) σ ∧ σ.Signs E S msg ∧ a.Ver (a.pk j) msg ∧
      S.B2 σ.body = m ∧ σ.mask = s)
    (fun j msg hj hn hs => by
      obtain ⟨key, e1, e2⟩ := a.step _ _ hs
      obtain rfl := (e1.inj (a.digest j hj)).2
      obtain ⟨σ, b1, b2⟩ := a.euf j msg hj (good j hj hn) e2
      exact ⟨_, σ.mask, σ.com, σ.flo, b2.2.1, b2.2.2.1, σ, msg, b1, b2, e2, rfl, rfl⟩) hq
  have e : σ.body = (Λ.B k).body (rest k) :=
    S.nocoll _ _ h5.1 (hB k hk hm).1 (h6.trans (hB k hk hm).2.symm)
  refine ⟨j, σ, msg, h1, good j h1 h2, h4, h5, hv, e, h3, Opens_unique ?_ ho⟩
  have := h5.2.2.2 i h3
  rw [e] at this
  simpa [Bun.body, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hi] using this

/-- Theorem A, case (c): a descriptor with au = ak. -/
theorem authority_descriptor (hB : Λ.Bound S rest) (a : Account E S ak) {k i o} (hk : k < Λ.N)
    (hm : (Λ.B k).mint = false) (hi : i ≤ (Λ.B k).n) (ho : E.Opens ((Λ.B k).L i) o) (hau : o.au = ak) :
    a.Saw ((Λ.B k).body (rest k)) i o :=
  Λ.quorum_saw hB a hk hm hi ho (hau ▸ Λ.authority hk hm hi ho)

/-- Theorem A, case (a): a nullifier of a note under ak, of any epoch, is published only by a spend of that
note, which a device was shown as such, with the note's value. -/
theorem authority_nullifier (hB : Λ.Bound S rest) (a : Account E S ak) {k i j y} {h : Note F} (hk : k < Λ.N)
    (hi : i ≤ (Λ.B k).n) (hh : E.NoteOK h) (hak : h.ak = ak) (hy : E.Nf h.mky j y) (hp : Λ.Pub k i y) :
    ∃ th, a.Saw ((Λ.B k).body (rest k)) i ⟨.sp, th, h.mky, ak, h.v⟩ := by
  obtain ⟨l, ⟨n, s, e⟩, _⟩ := Λ.no_burn hk hi hh hy hp
  have c := note_cm (Sp_ok Λ s) hh (note_mk (Sp_ok Λ s) hh e).1
  obtain ⟨_, _, _, ⟨_, ⟨th, _, _, o⟩, _⟩, _⟩ := s
  rw [e, c.1, c.2.1, hak] at o
  exact ⟨th, authority_descriptor Λ hB a hk (Λ.not_mint hk l) hi (o := ⟨.sp, th, h.mky, ak, h.v⟩) o rfl⟩

/-- Theorem A, case (b): the commitment or pad of an output made with au = ak is published only by an output
under ak, which a device was shown. For the commitment, it is that note with its value. -/
theorem authority_output (hB : Λ.Bound S rest) (a : Account E S ak) {k i d cm pad v y} (hk : k < Λ.N)
    (hi : i ≤ (Λ.B k).n) (ho : E.OutRel d cm pad ak v) (hy : y = cm ∨ y = pad) (hp : Λ.Pub k i y) :
    ∃ th cm' v', a.Saw ((Λ.B k).body (rest k)) i ⟨.ou, th, cm', ak, v'⟩ ∧ (y = cm → cm' = cm ∧ v' = v) := by
  obtain ⟨hm, th, cm', v', o, e⟩ := Λ.out_position hk hi ho hy hp
  exact ⟨th, cm', v', authority_descriptor Λ hB a hk hm hi o rfl, e⟩

/-- Theorem A, case (b): the change commitment of a fee slot made with au = ak is published only beside that
fee slot, which a device was shown. -/
theorem authority_change (hB : Λ.Bound S rest) (a : Account E S ak) {k i d cmF fee cap w xw} (hk : k < Λ.N)
    (hm : (Λ.B k).mint = false) (hi : i ≤ (Λ.B k).n) (hf : E.FeeRel d cmF ak fee cap w xw)
    (hp : Λ.Pub k i cmF) :
    (Λ.B k).L i = d ∧ ∃ th fo, a.Saw ((Λ.B k).body (rest k)) i ⟨.fs, th, fo, ak, w⟩ := by
  obtain ⟨_, e, _⟩ := Λ.no_block_fee hk hi hf hp
  obtain ⟨th, _, _, fo, _, b, _⟩ := hf
  exact ⟨e, th, fo, authority_descriptor Λ hB a hk hm hi (o := ⟨.fs, th, fo, ak, w⟩) (e ▸ b) rfl⟩

/-- No theft: a created note of the account counts as spent only if a member whose key is not leaked was
shown the spending transaction's body, with this note and its value at the spending position. -/
theorem main_authority (hB : Λ.Bound S rest) (a : Account E S ak) {n c} {h : Note F} (hn : n ≤ Λ.N)
    (hh : E.NoteOK h) (hak : h.ak = ak) (hc : h.cm = (Λ.B c.1).base c.2) (he : h.e0 = Λ.e c.1)
    (hs : Λ.Spent n c) : ∃ s ∈ Λ.acts n, Λ.Spends s c ∧
      ∃ th, a.Saw ((Λ.B s.1).body (rest s.1)) s.2 ⟨.sp, th, h.mky, ak, h.v⟩ := by
  obtain ⟨s, hs, nt, h1, h2, h3⟩ := hs
  have m : s.1 < n ∧ s.2 < (Λ.B s.1).n := by simpa [Ledger.acts] using hs
  refine ⟨s, hs, ⟨nt, h1, h2, h3⟩, ?_⟩
  have c := note_cm (Sp_ok Λ h1) hh (h2.trans hc.symm)
  have e := c.2.2 (h3.trans he.symm)
  obtain ⟨_, _, _, ⟨_, ⟨th, _, _, o⟩, _⟩, _⟩ := h1
  rw [e, c.1, c.2.1, hak] at o
  exact ⟨th, authority_descriptor Λ hB a (by omega) (Λ.not_mint (by omega) m.2) m.2.le
    (o := ⟨.sp, th, h.mky, ak, h.v⟩) o rfl⟩

open Classical in
/-- the value of the notes created by the first n entries that none of them spends -/
noncomputable def Ledger.unspent (n : Nat) : Int :=
  ((∑ c ∈ (Λ.items n).filter (fun c => ¬ Λ.Spent n c), E.cmVal ((Λ.B c.1).base c.2) : Nat) : Int)

theorem Ledger.unspent_nonneg (n : Nat) : 0 ≤ Λ.unspent n := Int.natCast_nonneg _

/-- Theorem S from the validator's rules and the derivations of the stamps. -/
theorem main_supply {K : Chain E} {cn : F} (A : Accepted K cn) (H : Hyp E cn) (φ : Filing K (A.ledger H))
    {n} (hn : n ≤ A.N) : -∑ k ∈ range n, ((A.B k).vbal + (A.B k).fee) = (A.ledger H).unspent n :=
  (A.ledger H).supply φ.filed hn

/-- Theorem S'. A block holds the entries a to b - 1. Each version k changes the transparent value by
vbal - phi k (K6), transactions with no bundle lower it by the fees fee0 that they pay, and the coinbase
adds cb, which with the mints is at most the subsidy and all fees (K7). Then the transparent value tv and
the unspent notes together rise by at most the subsidy. -/
theorem total_supply (hF : Λ.Filed) {a b} (hab : a ≤ b) (hb : b ≤ Λ.N) (phi : Nat → Int)
    (tv tv' cb fee0 subsidy : Int)
    (k6 : tv' = tv + ∑ k ∈ (Ico a b).filter (fun k => (Λ.B k).mint = false), ((Λ.B k).vbal - phi k) - fee0 + cb)
    (k7 : cb - ∑ k ∈ (Ico a b).filter (fun k => ¬ (Λ.B k).mint = false), ((Λ.B k).vbal + (Λ.B k).fee) ≤
      subsidy + fee0 + ∑ k ∈ (Ico a b).filter (fun k => (Λ.B k).mint = false), (phi k + (Λ.B k).fee)) :
    tv' + Λ.unspent b ≤ tv + Λ.unspent a + subsidy := by
  unfold Ledger.unspent
  rw [← Λ.supply hF hb, ← Λ.supply hF (hab.trans hb), ← sum_range_add_sum_Ico _ hab,
    ← sum_filter_add_sum_filter_not (Ico a b) (fun k => (Λ.B k).mint = false)]
  simp only [sum_add_distrib, sum_sub_distrib] at *
  omega

end LatticeNode
#print axioms LatticeNode.authority_descriptor
#print axioms LatticeNode.authority_nullifier
#print axioms LatticeNode.authority_output
#print axioms LatticeNode.authority_change
#print axioms LatticeNode.main_authority
#print axioms LatticeNode.main_supply
#print axioms LatticeNode.total_supply
