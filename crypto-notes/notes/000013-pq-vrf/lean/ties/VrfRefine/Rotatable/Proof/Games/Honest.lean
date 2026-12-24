import VrfRefine.Rotatable.Proof.Games.Encode
import VrfRefine.Rotatable.Proof.Model
import VrfRefine.Rotatable.Proof.Rotates
import VrfRefine.Rotatable.Proof.Direct
import Vrf.Vole.Proof.CompleteLaw
import Vrf.Transparency.Proof.Bytes.Shapes
import Vrf.Transparency.Proof.Keyed
/-! # Honest proofs of the model are accepted -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
variable {cap : ℕ} {g : Table cap}

theorem length_reveal {Z P ι S : Type} {V : Z → Type} (g : (z : Z) → V z) (X : P → S → Prog Z V (S × S)) (hid : ι → Prop) :
    ∀ (t : Tr P ι) s, (val g (t.reveal X hid s)).length = t.count hid
  | .leaf x, s => by rw [Tr.reveal, Tr.count, val_pure]; split <;> rfl
  | .node p l r, s => by
    rw [Tr.reveal, Tr.count]; split
    · rfl
    · simp only [val_bind, val_pure, List.length_append, length_reveal]
theorem count_copath (c : G.Chal) :
    (heap 2).count (fun x => x.2 = Gadget.part c x.1) + (heap 3).count (fun x => x.2 = Gadget.part c x.1) = (copath c).length := by
  have := count_heap c two_pos (by omega); have := count_heap c (p := 3) (by omega) (by omega)
  unfold Hid at *
  rw [← (tops_perm c).length_eq, tops_one, List.length_append]; omega
theorem prove_cases {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} {short} (g : (z : Z) → V z)
    (hT : O.T.Correct short) (hS : S.Exact) (hR : R.Graded (S.dm + 1)) {x w} (hw : R.Holds x w) : (val g (O.prove x w)).elim
    (∃ d a a0, O.Stuck short g (val g (O.C.third d a a0))) fun π => val g (O.verify x.1 π) = true ∧
      (∃ σ a δ, val g (O.T.reveal σ a δ π.later.c) = some π.opening) ∧ ∃ (u : _) (l : List R.Ch), l.length = R.more + 1 ∧
      π.later.m1 = x.2.2 u (l.drop R.more) ∧ ∀ r, π.later.msgs r = x.2.2 u (l.drop (R.more - 1 - r)) := by
  rw [Ops.prove_eq]
  simp only [val_bind, val_map]
  cases e : val g (O.search _ _ (List.finRange _)) with
  | none =>
    have := fun i => Ops.stuck_of_none hT e i (List.mem_finRange i)
    simp only [Ops.draft, Chain.talk, val_bind, val_pure] at this
    exact ⟨_, _, _, this⟩
  | some y =>
    refine ⟨Ops.val_verify g hT hS hR hw _ _ e, ?_⟩
    simp only [Ops.draft, Chain.talk, val_bind, val_pure]
    refine ⟨⟨_, _, _, (Ops.val_search g _ e).2.2⟩, _, _, ?_, ?_, fun _ => rfl⟩
    · rw [List.length_map]; exact (Chain.rounds_drop ..).1
    · rw [← List.map_drop, (Chain.rounds_drop ..).2]; rfl
section
variable {T R J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L)
theorem decode_encode' (hl : F.ℓ % 8 = 0) {co} (π : Proof (F.ops co)) (ho : π.opening.length = (tops π.later.c 1).length)
    (hc : (copath π.later.c).length ≤ 106) (m : ℕ → Fin 2 → K) (h0 : π.later.m1 = m 0) (h1 : ∀ r, π.later.msgs r = m (r.val + 1))
    (hm : ∀ t (i : Fin 2), (z.steps[t]?).elim 0 (·.size) ≤ i.val → m t i = 0) : F.decode (F.encode π) = some { π with } := by
  obtain ⟨σ, ⟨fix, side⟩, garbled, o, hidden, ⟨_, α, m1, msgs, a, c, ctr⟩⟩ := π
  obtain rfl : side = 0 := funext fun _ => funext fun p => (p.2 trivial).elim
  obtain rfl : m1 = m 0 := h0
  obtain rfl : msgs = fun r => m (r.val + 1) := funext h1
  exact decode_encode F hl σ fix garbled o hidden α a c ctr ho hc m hm
theorem stalls_of {co h} (lt : h < 2 ^ 256) (e : (F.ops co).Stuck (Vrf.Vole.Fits G (heap 2, heap 3) 106) g (h, 0)) : Stalls g := by
  refine ⟨h, lt, fun i hi ⟨a, b, c⟩ => ?_⟩
  have k := field_lt (out g (.last h i) 0 137) 121 7
  generalize hx : out g (.last h i) 0 137 = x at a b c k
  have := e ⟨128 * i + field x 121 7, show _ < 2 ^ 39 by omega⟩ (bits spotNo x) (by
    rw [val_map, val_hash]
    dsimp only
    rw [show (128 * i + field x 121 7) / 128 = i by omega, hx, if_pos ⟨a, by omega⟩]; rfl)
  exact this.elim (fun u => b ((chal_zero _).1 u)) fun u => u ((count_copath _).trans_le c)
theorem form_complete (hl : F.ℓ % 8 = 0) (gr : L.rel.Graded 9) {s w} (tr : L.True s (Lists.inK K (Sum.elim 0 w))) (co) :
    (val g (F.prove co s w)).elim (Stalls g) fun b => val g (F.verify s b) = true := by
  have hT := ops_correct F co
  have := prove_cases g hT Crt.exact_11_121 gr (L.complete s _ tr)
  rw [Form.prove, val_map]
  generalize val g ((F.ops co).prove _ _) = r at this
  rcases r with _ | π
  · obtain ⟨d, a, a0, e⟩ := this
    rw [val_map, val_hash] at e
    exact stalls_of F (field_lt ..) e
  obtain ⟨v, ⟨σ, k, δ, rv⟩, u, l, a, b, c⟩ := this
  have fit : (copath π.later.c).length ≤ 106 := (count_copath _).symm.trans_le ((hT.some g σ k δ _).1 (by rw [rv]; rfl))
  have len : π.opening.length = (tops π.later.c 1).length := by
    simp only [wholeTree, val_ite, val_bind, val_pure] at rv
    split at rv; · cases rv
    refine (congrArg List.length (Option.some.inj rv)).symm.trans ?_
    rw [List.length_append, length_reveal, length_reveal, (tops_perm _).length_eq]; exact count_copath _
  show val g (F.verify s (F.encode π)) = true
  rw [Form.verify, decode_encode' F hl π len fit (fun t => (L.say s (Sum.elim 0 w)).2 u (l.drop (z.steps.length - t))) b
    (fun r => by rw [c, Nat.sub_sub, add_comm]; rfl) fun t i hi => ?_]
  · exact v
  replace a : l.length = z.steps.length + 1 := a
  by_cases ht : t ≤ z.steps.length
  · obtain ⟨x, l', el⟩ := List.exists_cons_of_length_pos (l := l.drop (z.steps.length - t)) (by rw [List.length_drop]; omega)
    have n : l'.length = t := by have := congrArg List.length el; rw [List.length_drop, List.length_cons] at this; omega
    simp only [el]
    exact (L.shaped s _ u (x :: l')).1 i (by erw [Lists.told_length, n]; exact hi)
  · simp only [Lists.say, Nat.sub_eq_zero_of_le (not_le.1 ht).le, List.drop_zero, a, Nat.add_sub_cancel,
      List.getElem?_eq_none le_rfl]; rfl
end

variable {long : Bool} (ke : KeysExact)
include ke
theorem task_complete {κ N R W : Type} {z : Size} [Fintype κ] [Fintype N] [Fintype W]
    (A : Vrf.Transparency.Task Pub F320 F320 (keys long).J κ N R W z) (F : Form cap (A.lists (keys long))) (hl : F.ℓ % 8 = 0) {s k}
    (m : A.Means (keys long) s k) (co) :
    (val g (F.prove co s (A.fill (keys long) s k))).elim (Stalls g) fun π => val g (F.verify s π) = true :=
  form_complete F hl (task_fit ke long A).1 ((A.faithful (ke long)).1 s k m).1 co
theorem lookup_complete {n b} {p : Pub} {s : Fin n → F320 × F320} {k : Key long} (o : (keys long).opens p k)
    (e : ∀ i, (keys long).label k p (s i).1 = (s i).2) (co) :
    (val g ((lookup long n b).prove co (p, s) ((direct ..).fill (keys long) (p, s) fun _ => k))).elim (Stalls g) fun π =>
      val g ((lookup long n b).verify (p, s) π) = true := by
  have m : (direct Pub F320 F320 (keys long).J n).Means (keys long) (p, s) fun _ => k := ⟨fun _ => o, e, fun _ _ m => nomatch m⟩
  exact task_complete ke _ (lookup long n b) (by have := stringBits_le long; show (1 * stringBits long + n * 320) % 8 = 0; omega) m co
theorem key_complete {k : Key long × Pub} (o : (keys long).opens k.2 k.1) (co) :
    (val g (proveKey k co)).elim (Stalls g) fun π => val g (verifyKey long k.2 π) = true := by
  unfold proveKey verifyKey
  exact lookup_complete ke o (fun i => i.elim0) co
omit ke in
theorem elim_map {α β : Type} {m : Option α} {a : Prop} {f : α → Prop} {f' : β → Prop} {φ : α → β} (h : m.elim a f)
    (i : ∀ x, f x → f' (φ x)) : (m.map φ).elim a f' := by cases m; exacts [h, i _ h]
omit ke in
theorem labels_read {n} (y : Fin n → F320) (π : Bytes) : let b := ((List.ofFn y).flatMap fun a => le 40 (num320 a)) ++ π
    b.drop (40 * n) = π ∧ ∀ i : Fin n, el (number ((b.drop (40 * i)).take 40)) = y i := by
  induction n with
  | zero => exact ⟨rfl, nofun⟩
  | succ n ih =>
    have l (a) : (le 40 a).length = 40 := by simp [le]
    have d (a) (t : Bytes) (i) : (le 40 a ++ t).drop (40 * (i + 1)) = t.drop (40 * i) := by
      rw [mul_add, add_comm, ← List.drop_drop, List.drop_left' (l a)]
    simp only [List.ofFn_succ, List.flatMap_cons, List.append_assoc, d, Fin.forall_fin_succ, Fin.val_succ]
    exact ⟨(ih _).1, by rw [Fin.val_zero, mul_zero, List.drop_zero, List.take_left' (l _), el_le, el_num320], (ih _).2⟩
theorem labels_complete {n} (hn : n ≤ 65536) {k : Key long × Pub} (o : (keys long).opens k.2 k.1) (x : Fin n → Bytes) (co) :
    (val g (proveLabels k x co)).elim (Stalls g) fun π => val g (verifyLabels long k.2 x π) = some fun i => val g (eval k (x i)) := by
  have := lookup_complete (g := g) ke (b := false) (s := fun i => (val g (input (x i)), (keys long).label k.1 k.2 (val g (input (x i))))) o
    (fun _ => rfl) co
  simp only [proveLabels, val_bind, val_map, val_each, if_pos hn]
  refine elim_map this fun π this => ?_
  have rd := labels_read (fun i => (keys long).label k.1 k.2 (val g (input (x i)))) π
  simp only [verifyLabels, val_bind, val_each, val_pure, eval, val_map]
  rw [show ((List.ofFn _).flatMap fun a : F320 × F320 => le 40 (num320 a.2)) = (List.ofFn fun i => (keys long).label k.1 k.2
    (val g (input (x i)))).flatMap fun a => le 40 (num320 a) by rw [← List.flatMap_map Prod.snd fun a => le 40 (num320 a), List.map_ofFn]; rfl]
  simp only [rd.1, rd.2, this, hn, and_self, if_true]
theorem shard_complete (h : Builds long) {e} (s : Shard e) (k : Bool → Key long) (o : ∀ b, (keys long).opens (cond b s.even s.odd) (k b))
    (r : ∀ i, (s.rows i).2 = Nets.E (k true) ((remask s.odd s.even).1 * Nets.E (k false) (s.rows i).1 + (remask s.odd s.even).2)) (co)
    {w} (hw : ∀ b a, w (.inl (b, a)) = (keys long).fill (cond b s.even s.odd) (k b) a) :
    (val g ((shard h e).prove co s w)).elim (Stalls g) fun π => val g ((shard h e).verify s π) = true := by
  let A := (check h).task F320 F320 (order e) (fun (s : Shard e) b => cond b s.even s.odd) (fun s => remask s.odd s.even) Shard.rows
  obtain rfl : w = A.fill (keys long) s k := funext fun | .inl (b, a) => hw b a | .inr (a, _) => a.elim
  exact task_complete ke A (shard h e) (by have := stringBits_le long; show (2 * stringBits long) % 8 = 0; omega)
    ⟨o, nofun, fun i => (h.spec _ k _).2 (r i)⟩ co
theorem rotation_complete (h : Builds long) {k k' : Key long × Pub} (o : (keys long).opens k.2 k.1) (o' : (keys long).opens k'.2 k'.1)
    (ne : k.2.odd ≠ k'.2.odd) {y : List F320} {e} (he : e ≤ 5) (hy : y.length = 2 ^ (15 + e)) (co) :
    (val g (proveRotation h k k' y (y.map (relabel k k')) co)).elim (Stalls g) fun π =>
      val g (verifyRotation h k.2 k'.2 y (y.map (relabel k k')) π) = true := by
  obtain rfl : e = y.length.log2 - 15 := by rw [hy, Nat.log2_two_pow]; omega
  have c : k.2.odd ≠ k'.2.odd ∧ y.length.log2 - 15 ≤ 5 ∧ y.length = 2 ^ (15 + (y.length.log2 - 15)) ∧
    (y.map (relabel k k')).length = y.length := ⟨ne, he, hy, List.length_map _⟩
  simp only [proveRotation, verifyRotation, sized, if_pos c]
  refine shard_complete ke h _ (fun b => if b = k.2.odd then k'.1 else k.1) (fun b => ?_) (fun i => ?_) co fun _ _ => rfl
  · cases b <;> cases u : k.2.odd <;> simp only [u, rotate, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, cond]
    exacts [o', o, o, o']
  · have := relabel_row ne y[i.val]!
    have g : (y.map (relabel k k'))[i.val]! = relabel k k' y[i.val]! := by
      have : i.val < y.length := i.2.trans_eq hy.symm
      simp [this]
    cases u : k.2.odd <;> simp only [u, rotate, g, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] at this ⊢ <;> exact this
end VrfRefine.Rotatable.Play
