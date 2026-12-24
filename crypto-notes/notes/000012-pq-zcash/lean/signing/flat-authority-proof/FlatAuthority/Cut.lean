import FlatAuthority.Ledger
/-! Every message has a valid signature under a real check, so Honest can hold only for the signatures of a run.
Here a run comes with the list of its witnesses for A, and no_theft asks Honest only of the signatures in that list. -/
namespace SealedCell.Flat
open TowerField Leaf
variable {E : Env} {P : Par} {Q : Qy → Prop} {r : Nat} {V : Dg → Dg → (Nat → K) → Prop} {ws : List Wit}

/-- The key, message and signature of each check of each witness. -/
def sigs (E : Env) (r : Nat) (ws : List Wit) : List Triple :=
  ws.flatMap fun w => (List.range r).map fun j => ((w.c j).kd, ev E ((w.c j).msgIn w.m), (w.c j).sig)

/-- As Obj, with the witness taken from the list ws. -/
def Held (E : Env) (Q : Qy → Prop) (r : Nat) (ws : List Wit) (y : Dg) : Prop :=
  (∃ w ∈ ws, Rel E r w ∧ All Q (w.Q E r) ∧ y = ev E (w.out E r)) ∨ Td E Q

theorem Wit.p_vf (w : Wit) (i l) : ∀ n, w.p { E with Vf := V } i l n = w.p E i l n
  | 0 => rfl
  | n+1 => by simp only [Wit.p, w.p_vf i l n, Check.pol, Check.kr, climb_vf]; rfl
theorem Wit.Q_vf (w : Wit) : w.Q { E with Vf := V } r = w.Q E r := by
  simp only [Wit.Q, Wit.Qin, Wit.rkIn, Wit.p_vf, Check.Q, Check.kr, climbQ, climb_vf]; rfl

theorem Held.obj {y} (h : Held E Q r ws y) : Obj E Q r y := h.imp_left fun ⟨w, _, a⟩ => ⟨w, a⟩
theorem Held.more {y ws'} (s : ws ⊆ ws') (h : Held E Q r ws y) : Held E Q r ws' y := h.imp_left fun ⟨w, m, a⟩ => ⟨w, s m, a⟩
/-- The check may be replaced by any that accepts what it accepted among the signatures of ws. -/
theorem Held.check {y} (v : ∀ t ∈ sigs E r ws, E.Vf t.1 t.2.1 t.2.2 → V t.1 t.2.1 t.2.2) (h : Held E Q r ws y) :
    Held { E with Vf := V } Q r ws y :=
  h.imp (fun ⟨w, m, a, q, e⟩ => ⟨w, m,
    a.mono fun j l => v _ (List.mem_flatMap.2 ⟨w, m, List.mem_map.2 ⟨j, List.mem_range.2 l, rfl⟩⟩) (a .sig j l),
    fun z k => q z (w.Q_vf ▸ k), e⟩) (Td.mono fun _ => id)

/-- The ledger reads the signature check only through the authority proofs. -/
theorem reach_map {A A' s} (a : ∀ y, A y → A' y) (c : Reach E P Q A s) : Reach { E with Vf := V } P Q A' s := by
  induction c with
  | init => exact .init
  | tx t _ o b c i => exact .tx t i (o.mono (fun _ => id) a) b c
  | openOnly a b _ c i => exact .openOnly a b i c
  | close a b c d _ e f g h i j k =>
    exact tree_vf (V := V) E.depth 0 ▸ .close (E := { E with Vf := V }) a b c d k e f g h i fun y m => j y (treeQ_vf (V := V) E.depth 0 ▸ m)

/-- A run with witnesses ws is a run under the check that accepts just their signatures. -/
theorem Reach.cut {s} (c : Reach E P Q (Held E Q r ws) s) :
    Reach (E.cut (sigs E r ws)) P Q (Obj (E.cut (sigs E r ws)) Q r) s :=
  reach_map (fun _ h => (h.check fun _ m _ => m).obj) c

/-! Every run has such a list, of witnesses that meet the relation. -/
theorem Obj.held {y} (h : Obj E Q r y) : ∃ ws, (∀ w ∈ ws, Rel E r w) ∧ Held E Q r ws y :=
  h.elim (fun ⟨w, a, b⟩ => ⟨[w], List.forall_mem_singleton.2 a, .inl ⟨w, .head _, a, b⟩⟩) fun t => ⟨[], nofun, .inr t⟩
theorem tw_held {y} (t : Tw E Q (Obj E Q r) y) : ∃ ws, (∀ w ∈ ws, Rel E r w) ∧ Tw E Q (Held E Q r ws) y := by
  induction t with
  | zero => exact ⟨[], nofun, .zero⟩
  | p o => exact ⟨[], nofun, .p o⟩
  | au b c => obtain ⟨L, a, b⟩ := b.held; exact ⟨L, a, .au b c⟩
  | other b c => exact ⟨[], nofun, .other b c⟩
  | sn _ _ c l r =>
    obtain ⟨L, a, l⟩ := l; obtain ⟨M, b, r⟩ := r
    exact ⟨L ++ M, List.forall_mem_append.2 ⟨a, b⟩, .sn (Tw.mono (V := E.Vf) (fun _ => id) (fun _ => .more (List.subset_append_left _ _)) l)
      (Tw.mono (V := E.Vf) (fun _ => id) (fun _ => .more (List.subset_append_right _ _)) r) c⟩
  | left _ c i => obtain ⟨L, a, i⟩ := i; exact ⟨L, a, .left i c⟩
  | right _ c i => obtain ⟨L, a, i⟩ := i; exact ⟨L, a, .right i c⟩
  | td t => exact ⟨[], nofun, .td t⟩
theorem ok_held {x} {t : Tx} (h : t.OK E P Q (Obj E Q r) x) : ∃ ws, (∀ w ∈ ws, Rel E r w) ∧ t.OK E P Q (Held E Q r ws) x := by
  obtain ⟨b, c⟩ | ⟨S, b, c, d⟩ := h.c3
  · obtain ⟨L, a, c⟩ := c.held; exact ⟨L, a, h.c1, h.c2, .inl ⟨b, c⟩, h.tok, h.q⟩
  · obtain ⟨L, a, c⟩ := tw_held c; exact ⟨L, a, h.c1, h.c2, .inr ⟨S, b, c, d⟩, h.tok, h.q⟩
theorem Reach.held {s} (c : Reach E P Q (Obj E Q r) s) : ∃ ws, (∀ w ∈ ws, Rel E r w) ∧ Reach E P Q (Held E Q r ws) s := by
  induction c with
  | init => exact ⟨[], nofun, .init⟩
  | tx t _ o b c i =>
    obtain ⟨L, d, i⟩ := i; obtain ⟨M, e, o⟩ := ok_held o
    exact ⟨L ++ M, List.forall_mem_append.2 ⟨d, e⟩, .tx t (reach_map (V := E.Vf) (fun _ => .more (List.subset_append_left _ _)) i)
      (Tx.OK.mono (V := E.Vf) (fun _ => id) (fun _ => .more (List.subset_append_right _ _)) o) b c⟩
  | openOnly a b _ c i => obtain ⟨L, d, i⟩ := i; exact ⟨L, d, .openOnly a b i c⟩
  | close a b c d _ e f g h i j k => obtain ⟨L, v, k⟩ := k; exact ⟨L, v, .close a b c d k e f g h i j⟩
/-- The signatures of witnesses that meet the relation are valid. -/
theorem sigs_valid (h : ∀ w ∈ ws, Rel E r w) : Valid E (sigs E r ws) := fun t m => by
  obtain ⟨w, a, m⟩ := List.mem_flatMap.1 m; obtain ⟨j, l, rfl⟩ := List.mem_map.1 m
  exact h w a .sig j (List.mem_range.1 l)

/-! Accounts and approvals do not read the check. -/
theorem ktree_vf {f} : ∀ k o, ktree { E with Vf := V } f k o = ktree E f k o
  | 0, _ => rfl
  | k+1, _ => by simp only [ktree, ktree_vf k]; rfl
theorem ktreeQ_vf {f} : ∀ k o, ktreeQ { E with Vf := V } f k o = ktreeQ E f k o
  | 0, _ => rfl
  | k+1, _ => by simp only [ktreeQ, ktree_vf, ktreeQ_vf k]
theorem pol_vf (a : Acct) : a.pol { E with Vf := V } = a.pol E := by simp only [Acct.pol, Acct.kr, ktree_vf]; rfl
theorem qs_vf (a : Acct) : a.qs { E with Vf := V } = a.qs E := by simp only [Acct.qs, Acct.kr, ktree_vf, ktreeQ_vf]; rfl
theorem press_vf {p : Press} (h : p.OK E P Q) : p.OK { E with Vf := V } P Q :=
  ⟨h.a1, by simp only [pol_vf]; exact h.a2, h.gate, h.rest, by simp only [Out.Own, Out.note, pol_vf]; exact h.a3, h.a4,
    by simp only [qs_vf]; exact h.key⟩
/-- Honest passes to a check that accepts less. -/
theorem honest_less {log att key x tx} (v : ∀ m s, V key m s → E.Vf key m s) (H : Honest E P Q log att key x tx) :
    Honest { E with Vf := V } P Q log att key x tx :=
  ⟨fun m s e => (H.euf m s (v m s e)).imp_left fun ⟨p, a, b, c, d⟩ => ⟨p, a, b, press_vf c, d⟩, H.b2, H.tag⟩

/-- no_theft for a run under any check, with no forgery among the signatures of the run's witnesses. -/
theorem no_theft_run (J : Inj E Q) (r16 : r ≤ 16) {s N log att} {a : Acct} {leak : List Nat} (c : Reach E P Q (Held E Q r ws) s)
    (o : Opens E Q N) (f : N.nf E ∈ s.filed) (e : N.pol = a.pol E) (q : All Q (a.qs E)) (l : leak.length < a.t.toNat)
    (H : ∀ u ∈ s.acc, ∀ j < a.n, j ∉ leak → Honest (E.cut (sigs E r ws)) P Q log att (a.kd j) u.1 u.2) :
    ∃ u ∈ s.acc, ∃ p ∈ log, p.OK E P Q ∧ p.eff = u.2.toEff ∧
      (∃ i c, p.mask.testBit i ∧ u.2.cells[i]? = some c ∧ (N.nf E = c.nf0 ∨ N.nf E = c.nf1)) ∧ (∃ j < a.n, j ∉ leak ∧ p.key = a.kd j) ∧
      (∃ r ∈ p.refs, r.pol E = a.pol E ∧ p.k.val ≤ r.kmax) ∧
      (s.ctx[p.eff.h - P.del p.k]?.map (·.2)) = some p.hash ∧ u.1.length ≤ (p.eff.h - P.del p.k) + P.del p.k + 64 := by
  obtain ⟨u, m, p, n, k, z⟩ := no_theft (E := E.cut (sigs E r ws)) (N := N) ⟨J.inj, J.nz⟩ r16 (Reach.cut c) o f
    (e.trans (pol_vf a).symm) (qs_vf a ▸ q) l H
  simp only [pol_vf] at z
  exact ⟨u, m, p, n, press_vf (E := E.cut (sigs E r ws)) (V := E.Vf) k, z⟩
end SealedCell.Flat
#print axioms SealedCell.Flat.no_theft_run
#print axioms SealedCell.Flat.Reach.held
