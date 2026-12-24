import SharedAccounts.FoundingExample
import SharedAccounts.GateToChain
/-! With fewer corrupt seats than the threshold, a spend has an honest approval. The compared word does not count the seats. Seeds 11 and 12 mean to share a 2-of-2 account; the host adds two seats of its own (13, 14). -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
/-- B lists the seats whose keys are bad -/
theorem spend_honest {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D} {r d : Nat} {m : Mask W} {KL} {z : WB W} {iss : W → List (Card W)}
    (c : Cx o P D) (is : ∀ sd, ∀ x ∈ iss sd, Iss o P D r d KL sd x) {bad Lg Lf} (lg : ∀ x ∈ Lg, x.1.Any o P D d x.2) (lf : ∀ x ∈ Lf, x.1.Ok F D d m KL x.2)
    {sd x t l v a} {K : PK W} (mx : x ∈ iss sd) (pc : polL o d t l v ⊆ D) (e : auL o d t l v = x.avk o d sd) (au : x.avk o d sd = K.au)
    (h : F.B (SgL o d (VerLists bad Lg Lf) D) D z) (s : a ∈ F.sps z) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P)
    (n2 : ∀ f ∈ Lf, ∀ u, opn o d m (findKey o f.1.sd) f.1.q.hd = some u → ¬ TagForged o d iss f.1.sd (u.card o KL d f.1.sd)) {B : List Nat} (few : B.length < t.toNat)
    (hB : ∀ i ws, (DomainTagNumber.kl, ws) ∈ D → l[i]? = some (o.H DomainTagNumber.kl ws) → bad (ws.headD (zero o)) → i ∈ B) :
    ∃ p ∈ Lg, ¬ bad p.1.c.key ∧ p.1.c.avk o d p.1.sd = K.au ∧ p.1.q.hd = z.b.toHd ∧ a.note o P ∈ p.1.q.acts true := by
  obtain ⟨ps, nd, le, al⟩ := spend c is lg lf mx pc e au h s kc pk
  obtain ⟨i, mi, nb⟩ : ∃ i ∈ ps, i ∉ B := Classical.byContradiction fun n => by
    have := (subperm_of_subset nd fun i mi => Classical.byContradiction fun q => n ⟨i, mi, q⟩).length_le; omega
  obtain ⟨ws, w1, w2, b | ⟨p, mp, k, g1, g2, g3, _⟩ | ⟨f, mf, u, ou, tf⟩⟩ := al i mi
  · exact (nb (hB i ws w1 w2 b)).elim
  · exact ⟨p, mp, fun b => nb (hB i ws w1 w2 (k ▸ b)), g1, g2, g3⟩
  · exact (n2 f mf u ou tf).elim
/-- the same from the runs of the gate: a device whose key is not bad released signatures on a request that shows this spend -/
theorem gate_spend {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D} {r d tf : Nat} {m : Mask W} {KL} {E : W → Firm W} {tm lv vs Z M} {bad : W → Prop} {G : List (GateRun E)}
    (c : Cx o P D) (rl : r < 256) (ok : ∀ g ∈ G, g.Ok F D r d tf m KL tm (issOf G)) (H : F.Ok (SgL o d (fun s => bad s.1 ∨ ∃ g ∈ G, s ∈ g.y.pool) D) D lv vs Z M)
    {sd x t l v z a} {K : PK W} (mx : x ∈ issOf G sd) (pc : polL o d t l v ⊆ D) (e : auL o d t l v = x.avk o d sd) (au : x.avk o d sd = K.au)
    (mz : z ∈ Z) (s : a ∈ F.sps z) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) {B : List Nat} (few : B.length < t.toNat)
    (hB : ∀ i ws, (DomainTagNumber.kl, ws) ∈ D → l[i]? = some (o.H DomainTagNumber.kl ws) → bad (ws.headD (zero o)) → i ∈ B) :
    ∃ g ∈ G, ∃ b tx u q, g.a = .base b tx u ∧ (E g.sd).O.req b = some q ∧ q.hd = z.b.toHd ∧ a.note o P ∈ q.acts true ∧ ∃ k, ¬ bad k ∧ (k, q.msg o P) ∈ g.y.pool := by
  obtain ⟨Lg, Lf, ⟨-, u⟩, w⟩ := gate_world c rl ok H
  obtain ⟨p, mp, nb, _, g2, g3⟩ := spend_honest c w.is w.lg w.lf mx pc e au (w.H.body z mz).1 s kc pk w.n2 few hB
  obtain ⟨g, mg, _, e1, n, b, tx, u, e2, e3⟩ := u p mp
  obtain ⟨y, my⟩ := exists_mem_of_ne_nil _ n
  exact ⟨g, mg, b, tx, u, _, e2, e3, g2, g3, _, nb, e1 ▸ ((w.lg p mp).2 y my).2.2.1 ▸ my⟩
end LedgerRules.Safe
namespace LedgerRules.Safe.SetupScenes
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
def J4 (p : Nat) : Jn Nat := ⟨lab, 6, 2, p, [11, 12, 13, 14].map (leafOf o KL · lab), [11, 12, 13, 14].map fun s => partOf o (findKey o s) (nu o lab), 1, 2, 3, 4⟩
/-- both devices draw one word and join; the host's seats alone meet the policy. The join screen shows t and n (gate_join), so only a user who reads them refuses. -/
theorem extra_seats : (J4 0).word o P0 KL 2 11 = (J4 1).word o P0 KL 2 12 ∧ (join o P0 KL 4 2 11 (J4 0)).isSome = true ∧ (join o P0 KL 4 2 12 (J4 1)).isSome = true ∧
    let u := (J4 0).op o P0 2 []; let rows := rowsL o 4 2 u.t u.lv (o.H DomainTagNumber.hv [u.vr o]) (fun i => myLeaf o KL (11 + i) lab) [2, 3]
    (J4 0).word o P0 KL 2 11 = some (u.avk o 2) ∧ P0.ok ((quorum 4 2).met (val o) (u.avk o 2) 7 rows) = true ∧
    (ports (val o) 7 rows).all (fun x => [13, 14].any fun s => x.1 == (myLeaf o KL s lab).1) = true := by decide +kernel
def Sc.seats (s : Sc) : Bool := s.x.n == 3 && s.x.label == lab && leafOf o KL 11 lab != leafOf o KL 12 lab && [11, 12].all fun d => !s.bad.contains (myLeaf o KL d lab).1
theorem s0_seats : s0.all Sc.seats = true := by decide +kernel
theorem leaf_key {W : Type} [DecidableEq W] {o : Ops W} {P D KL d lb ws} (c : Cx o P D) (a : (DomainTagNumber.kl, [(myLeaf o KL d lb).1, (myLeaf o KL d lb).2]) ∈ D) (m : (DomainTagNumber.kl, ws) ∈ D)
    (e : o.H DomainTagNumber.kl ws = leafOf o KL d lb) : ws.headD (zero o) = (myLeaf o KL d lb).1 := by rw [(c.nc.args m a e).2]; rfl
attribute [local irreducible] mix myLeaf leafOf Jn.fill Jn.card opn findKey
/-- spend_honest applied: 2 of 3, one bad seat (premises: inst, s0_more, s0_seats) -/
theorem inst_honest {s : Sc} {z} (p : Prem s z) (g : s.more = true) (u : s.seats = true) : ∃ y ∈ s.Z, ∃ p ∈ s.Lg, p.1.c.key ∉ s.bad ∧ p.1.q.hd = y.b.toHd := by
  simp only [Sc.seats, Sc.more, any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, all_cons, all_nil, Bool.not_eq_true', and_true] at g u
  obtain ⟨⟨⟨⟨⟨_, J⟩, mj, rfl, w⟩, y, my, a, ma, pk⟩, _⟩, _⟩ := g; obtain ⟨⟨⟨n3, lb⟩, ne⟩, b1, b2⟩ := u
  have bD : s.B ⊆ s.D := fun _ a => mem_append_left _ (mem_append_right _ a)
  simp only [Sc.B, append_subset, cons_subset] at bD
  have jc := (append_subset.1 (show _ ⊆ s.D from fun _ a => bD.1.1.1.1.1.2 (mem_flatMap.2 ⟨_, mj, a⟩))).2
  have k : cardC o 2 11 s.x ⊆ s.D ∧ Small s.x := ⟨fun _ a => p.sc.1 (.tail _ (mem_append_left _ (mem_append_left _ a))), p.sc.2⟩
  obtain ⟨l, _, e, pc, ln, _, t, _, _, lf⟩ := policy (hon := [12]) p.c p.is p.h k p.n0 fun _ => forall_mem_cons.2 ⟨⟨J, w, jc⟩, nofun⟩
  obtain ⟨_, w⟩ | ⟨mi, _⟩ := found_chain p.c p.is (by decide) p.lg p.lf p.H p.h p.sc p.mz p.lt p.ho p.hc
  · exact (p.n0 w).elim
  rw [lb] at lf; obtain ⟨i, ei⟩ := getElem?_of_mem (lf 11 (.head _)); obtain ⟨j, ej⟩ := getElem?_of_mem (lf 12 (.tail _ (.head _)))
  have li := (List.getElem?_eq_some_iff.1 ei).1; have lj := (List.getElem?_eq_some_iff.1 ej).1
  have ij : i ≠ j := fun q => ne (Option.some.inj (ei.symm.trans (q ▸ ej)))
  have no {d n : Nat} {ws} (c : klC d ∈ s.D) (b : s.bad.contains (myLeaf o KL d lab).1 = false) (q : l[n]? = some (leafOf o KL d lab)) (m : (DomainTagNumber.kl, ws) ∈ s.D)
      (v : l[n]? = some (o.H DomainTagNumber.kl ws)) : ws.headD (zero o) ∉ s.bad := fun x => by
    rw [leaf_key p.c c m (Option.some.inj (v.symm.trans q))] at x; exact Bool.false_ne_true (b.symm.trans (contains_iff_mem.2 x))
  obtain ⟨q, mq, nb, _, hd, _⟩ := spend_honest (B := [3 - i - j]) p.c p.is p.lg p.lf (K := pakV o (s.x.avk o 2 11) s.x.vr 3) mi pc e.symm rfl (p.H.body y my).1 ma bD.2.2.2 pk p.n2 t fun n ws m v b => by
    have := (List.getElem?_eq_some_iff.1 v).1
    have : n ≠ i := fun q => no bD.2.1 b1 (q ▸ ei) m v b
    have : n ≠ j := fun q => no bD.2.2.1 b2 (q ▸ ej) m v b
    exact mem_singleton.2 (by omega)
  exact ⟨y, my, q, mq, nb, hd⟩
end LedgerRules.Safe.SetupScenes
#print axioms LedgerRules.Safe.spend_honest
#print axioms LedgerRules.Safe.gate_spend
#print axioms LedgerRules.Safe.SetupScenes.extra_seats
#print axioms LedgerRules.Safe.SetupScenes.inst_honest
