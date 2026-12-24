import LatticeNode.Evidence
import LatticeNode.Supply
import LatticeNode.Authority
/-! From derivable stamps and the validator's filing to the hypotheses of the ledger theorems. -/
namespace LatticeNode
open Polynomial
variable {F : Type} [Field F] {E : Env F}

/-- r is a root of a derivable stamp whose anchor is canonical at position P -/
def Chain.Covers (K : Chain E) (cn : F) (P : Nat) (r : F) : Prop :=
  ∃ a S, Stamp E cn a S ∧ K.At a P ∧ S.eval r = 0
theorem Chain.Covers.fact {K : Chain E} {cn P r} (H : Hyp E cn) (h : K.Covers cn P r) :
    E.Fact K.histW P r := by
  obtain ⟨a, S, h1, h2, h3⟩ := h; exact fact_root_weak K H h1 h3 h2

/-- Native filing: occ q lists the occurrences (entry, slot) in the chunk ticked at q. -/
structure Filing (K : Chain E) (Λ : Ledger E K.histW) where
  occ : Nat → List (Nat × Nat)
  cont : ∀ q j nm lh c, q < K.len → K.tick q = .st j nm lh c →
    c = (occ q).map (fun o => (Λ.B o.1).base o.2) ∧ (occ q).Nodup ∧
    ∀ o ∈ occ q, o.1 < Λ.N ∧ o.2 ≤ (Λ.B o.1).n ∧ Λ.e o.1 = j
  once : ∀ q q' o, q < K.len → q' < K.len → o ∈ occ q → o ∈ occ q' → q = q'
  all : ∀ k i, k < Λ.N → i ≤ (Λ.B k).n →
    ∃ q nm lh c, q < K.len ∧ K.tick q = .st (Λ.e k) nm lh c ∧ (k, i) ∈ occ q
  before : ∀ k P q o, k < Λ.N → Λ.Anc k P → q < P → q < K.len → o ∈ occ q → o.1 < k

theorem Filing.sqf {K : Chain E} {Λ : Ledger E K.histW} (φ : Filing K Λ) {j} (hu : Λ.Uniq j) : K.Sqf j := by
  apply K.sqf_of
  · intro q nm lh c hq ht
    obtain ⟨rfl, h2, h3⟩ := φ.cont q j nm lh c hq ht
    refine List.Nodup.map_on (fun o ho o' ho' h => ?_) h2
    have := hu o.1 o.2 o'.1 o'.2 (h3 o ho).1 (h3 o' ho').1 (h3 o ho).2.1 (h3 o' ho').2.1
      (h3 o ho).2.2 (h3 o' ho').2.2 h
    exact Prod.ext this.1 this.2
  · intro q q' x hq hq' hx hx'
    obtain ⟨nm, lh, c, ht, hx⟩ := K.mem_chunk.mp hx
    obtain ⟨nm', lh', c', ht', hx'⟩ := K.mem_chunk.mp hx'
    obtain ⟨rfl, _, h3⟩ := φ.cont q j nm lh c hq ht
    obtain ⟨rfl, _, h3'⟩ := φ.cont q' j nm' lh' c' hq' ht'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o', ho', h⟩ := List.mem_map.mp hx'
    have := hu o'.1 o'.2 o.1 o.2 (h3' o' ho').1 (h3 o ho).1 (h3' o' ho').2.1 (h3 o ho).2.1
      (h3' o' ho').2.2 (h3 o ho).2.2 h
    exact φ.once q q' o hq hq' ho ((Prod.ext this.1 this.2 : o' = o) ▸ ho')

theorem Filing.filed {K : Chain E} {Λ : Ledger E K.histW} (φ : Filing K Λ) : Λ.Filed := by
  constructor
  · rintro k P j y hk hP ⟨q, nm, lh, c, h1, h2, ht, hy⟩
    obtain ⟨rfl, _, h3⟩ := φ.cont q j nm lh c h2 ht
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
    exact ⟨o.1, o.2, φ.before k P q o hk hP h1 h2 ho, (h3 o ho).2.1, (h3 o ho).2.2, rfl⟩
  · intro k i hk hi hu hout
    obtain ⟨q, nm, lh, c, h1, ht, ho⟩ := φ.all k i hk hi
    refine hout ((φ.sqf hu).simple _) ⟨q, nm, lh, c, h1, h1, ht, ?_⟩
    rw [(φ.cont q _ nm lh c h1 ht).1]
    exact List.mem_map.mpr ⟨(k, i), ho, rfl⟩

/-- What the validator checks: the native rules of Ledger, and every expected root is a root of a
derivable stamp at a canonical (for actions: allowed) anchor. -/
structure Accepted (K : Chain E) (cn : F) where
  N : Nat
  B : Nat → Bun F
  G : Nat
  /-- anchor positions allowed for entry k -/
  Anc : Nat → Nat → Prop
  G_le : G ≤ E.EL + 1
  n_le : ∀ k, k < N → (B k).n + 1 ≤ 244
  x_lt : ∀ k, k < N → (B k).x < 2^32
  live : ∀ k, k < N → (B k).t ≤ (B k).x ∧ (B k).x < (B k).t + G
  mono : ∀ k k', k ≤ k' → k' < N → (B k).t ≤ (B k').t
  fee_le : ∀ k, k < N → (B k).fee < 2^64
  vbal_le : ∀ k, k < N → |(B k).vbal| < 2^64
  rootD : ∀ k i, k < N → i < (B k).n → ∃ r P, Anc k P ∧
    E.Hs .dg [(B k).L i, (B k).tg0 i, (B k).tg1 i, ((B k).x : F)] r ∧ K.Covers cn P r
  rootF : ∀ k, k < N → (B k).mint = false → ∃ r P,
    E.Hs .fee [(B k).L (B k).n, ((B k).fee : F), (B k).cmF, ((B k).x : F)] r ∧ K.Covers cn P r
  rootB : ∀ k, k < N → (B k).mint = false → ∃ D r P, E.DCh 0 (B k).L (((B k).n + 1 + 2) / 3) D ∧
    E.Hs .bd [(B k).m, D, ((B k).vbal : F), (((B k).n + 1 : Nat) : F)] r ∧ K.Covers cn P r
  mintOK : ∀ k, k < N → (B k).mint = true → (B k).n = 0 ∧ ∃ rcm pk psi y, ∃ v : Nat,
    E.Hs .mint y psi ∧ E.Hs .cm [rcm, pk, (v : F), psi] (B k).cmF ∧ v ≤ MAXM ∧
    (B k).vbal + (B k).fee = -v
  fwdW : ∀ k i k' i', k' < N → i ≤ (B k).n → i' ≤ (B k').n → Lt2 k i k' i' →
    (B k').t < ((B k).x / E.EL + 2) * E.EL →
    (B k').base i' ≠ (B k).fwd i ∧ (B k').fwd i' ≠ (B k).fwd i
  baseW : ∀ k i k' i', k' < N → i < (B k).n → i' < (B k').n → Lt2 k i k' i' →
    (B k').t < ((B k).x / E.EL) * E.EL → (B k').tg1 i' ≠ (B k).tg0 i

def Accepted.ledger {K : Chain E} {cn : F} (A : Accepted K cn) (H : Hyp E cn) : Ledger E K.histW where
  N := A.N
  B := A.B
  G := A.G
  Anc := A.Anc
  G_le := A.G_le
  n_le := A.n_le
  x_lt := A.x_lt
  live := A.live
  mono := A.mono
  fee_le := A.fee_le
  vbal_le := A.vbal_le
  mintOK := A.mintOK
  fwdW := A.fwdW
  baseW := A.baseW
  rootD := fun k i hk hi => by
    obtain ⟨r, P, a, b, c⟩ := A.rootD k i hk hi; exact ⟨r, P, a, b, c.fact H⟩
  rootF := fun k hk hm => by
    obtain ⟨r, P, b, c⟩ := A.rootF k hk hm; exact ⟨r, P, b, c.fact H⟩
  rootB := fun k hk hm => by
    obtain ⟨D, r, P, a, b, c⟩ := A.rootB k hk hm; exact ⟨D, r, P, a, b, c.fact H⟩

/-- End to end in the ideal system: derivable stamps + native rules + filing give no mint, at every prefix. -/
theorem Accepted.no_mint {K : Chain E} {cn : F} (A : Accepted K cn) (H : Hyp E cn)
    (φ : Filing K (A.ledger H)) {M} (hM : M ≤ A.N) :
    ∑ k ∈ Finset.range M, ((A.B k).vbal + (A.B k).fee) ≤ 0 :=
  (A.ledger H).no_mint φ.filed hM
theorem Accepted.no_double_spend {K : Chain E} {cn : F} (A : Accepted K cn) (H : Hyp E cn)
    (φ : Filing K (A.ledger H)) {k i k' i' n n'} (hk : k < A.N) (hk' : k' < A.N)
    (hi : i < (A.B k).n) (hi' : i' < (A.B k').n) (h : (A.ledger H).Sp k i n) (h' : (A.ledger H).Sp k' i' n')
    (hc : n.cm = n'.cm) (h0 : n.e0 = n'.e0) : k = k' ∧ i = i' :=
  (A.ledger H).no_double_spend φ.filed hk hk' hi hi' h h' hc h0
theorem Accepted.sqf {K : Chain E} {cn : F} (A : Accepted K cn) (H : Hyp E cn)
    (φ : Filing K (A.ledger H)) (j : Nat) : K.Sqf j := φ.sqf ((A.ledger H).uniq j)
#print axioms Filing.filed
#print axioms Accepted.no_mint
#print axioms Accepted.no_double_spend
#print axioms Accepted.sqf
end LatticeNode
