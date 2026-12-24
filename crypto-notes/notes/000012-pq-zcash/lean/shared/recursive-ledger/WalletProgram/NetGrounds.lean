import WalletProgram.NodePoolHalf
import WalletProgram.NetMessages
/-! The bridge in the form of the calls interface: one list of a run's blocks; on any clean list above it each accepted chain has its Ground. -/
namespace LedgerRules.HushGames.OnceLinks
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.Safe.StandaloneCircuits
variable {S : Setup} (F : Fam S.o S.b0.par S.Hs) (sp : Nat → Bool) {P : Prog (net S)}
def nodeC (Y : Lst P) : Cs := .join (Y.blk.map fun x => ⟨blkD S F sp x.1 x.2.1 x.2.2, blkH S F x.1 x.2.1 x.2.2, blkL S (x.2.1 :: x.1), []⟩)
variable {F sp} (ti : Tie S F sp)
include ti
theorem nodeC_wf (Y : Lst P) : (nodeC F sp Y).Wf S := .join (forall_mem_map.2 fun x _ =>
  ⟨fun y m => ((forms ti x.2.2).1 y m).imp_right fun h => ⟨h.1, Nat.lt_trans h.2 (by decide)⟩, fun y m => ((forms ti x.2.2).2.1 y m).imp_right (form_mono (nil_subset _)),
    fun y m => Nat.lt_trans ((forms (b := x.2.1) ti x.2.2).2.2 y m) (by decide), nofun⟩)
variable (k : LaneTies S.c S.net.H) {U : Univ P} {Y : Lst P} (i : U.In Y) {a : Cs} (s : (nodeC F sp Y).Sub a) (g : Good S a)
include k i s g
/-- sg: the signatures by height, those of b being s0; every suffix is Fresh (premise of oks) -/
theorem grounds {c b t s0} (h : U.ch c) (u : U.blk c b t) (o : ok S c b t = some s0) : ∃ w sg, sg c.length = s0 ∧ Gd S w sg (b :: c) ∧ Lis S F sp w a.D a.D2 (b :: c) ∧ (∀ r, r <:+ b :: c → Fresh (chOf S r)) ∧
    ∀ Sh, Sh.flatMap (cSec S.c) ⊆ a.B → ∃ G : Ground S (SgB S sg a.D (b :: c)) a.D a.D2 a.B Sh (b :: c), G.F = mix S F sp := by
  obtain ⟨w, sg, d, -, e, v⟩ := gd_of h u o
  have z := fun x r m => s.of_join (mem_map_of_mem (i.blk (v x r m)))
  have l : Lis S F sp w a.D a.D2 (b :: c) := fun x r m => ⟨(z x r m).D, (z x r m).D2⟩
  refine ⟨w, sg, e, d, l, fun r m => ?_, fun _ q => ⟨ground ti d g.nc g.nc2 l k (z _ _ (suffix_refl _)).B q g.ncL, rfl⟩⟩
  obtain _ | ⟨x, r⟩ := r; exact ⟨.nil, .nil⟩
  exact (lane (Sh := []) ti k (d.suf m) (z x r m).B (nil_subset _) g.ncL).2.2
/-- the pool half, in the terms of the node definitions; kc: the calls of the notes that the key reads -/
theorem node_note {c b t s0} (h : U.ch c) (u : U.blk c b t) (o : ok S c b t = some s0) {key p} (ko : KeyOk S a key p)
    (kc : ∀ t ∈ bodies S b, ∀ y ∈ seen S key (b :: c), y.calls (F.N 0).sc (t.x.toNat + 1) ⊆ a.D) {x e} (mx : x ∈ txsOf S b) (k0 : e.kind = 0) (ht : hit S key c b x e = true) :
    ∃ J : List Nat, J.Nodup ∧ J ≠ [] ∧ key.t ≤ J.length ∧ ∀ j ∈ J, j < p.ks.length ∧ ∃ vk m, (vk, m) ∈ s0 ∧ At p key j vk ∧ Msg S a key m x.id := by
  obtain ⟨_, sg, rfl, -, -, -, G⟩ := grounds ti k i s g h u o
  obtain ⟨G, e⟩ := G [] (nil_subset _)
  obtain ⟨-, t, -, -, id, _, _, ⟨J, n, ne, l, f⟩, ⟨z, mz, -, ez⟩, r⟩ := node_pool G ko.au ko.pol (by rw [e]; exact kc) mx k0 ht
  exact ⟨J, n, ne, ko.t ▸ l, fun j m => have ⟨y, q, v⟩ := f j m; ⟨(List.getElem?_eq_some_iff.1 q).1, _, _, v, .inl ⟨y, q, rfl⟩,
    .inl ⟨⟨z, mz, ez⟩, fun au q x y z => (r au q x y z).imp_right fun e => by rw [e, id]⟩⟩⟩
#print axioms nodeC_wf
#print axioms grounds
#print axioms node_note
end LedgerRules.HushGames.OnceLinks
