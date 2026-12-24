import PrunedLedger.StepBox
import PrunedLedger.PlanOrderRing
import Ledger.FinderTransfer
/-! Released roots as given starting points: a reachable box with a clean call list is Good; under premises on handles, a derived form with a handle copies a release (held). -/
namespace PrunedLedger.M
variable {P : Rows} {T : Table} {S' : Scheme Nat} {dc : Nat} {H H' : Hash Nat} {b b' : Bx} {r : Row}
def Val (H : Hash Nat) (b : Bx) (c : Call) (v : Nat) : Prop := c ∈ b.L ∧ H c.1 c.2 = v
def Ans (H : Hash Nat) (b : Bx) (v : Nat) : Prop := v ∈ 0 :: b.L.map (·.val H)
def Rl (b : Bx) (p : Form → Nat → Prop) : Prop := ∃ ρ ∈ b.rel, ∃ j < ρ.2.1.eff.c, p ρ.2.1 j
def SIt (H : Hash Nat) (b : Bx) (s : Nat) (Y : Form) (j : Nat) : Prop :=
  ∃ tx a, Val H b (.tx, Y.eff.args) tx ∧ Val H b (.is, Y.eff.a j :: tx :: a) s
def Src (P : Rows) (H : Hash Nat) (b : Bx) : Call → Prop
  | (.jn, _) | (.ls, _) => False
  | (.iv, a) => ∃ x : Inst, x.body = a ∧ x.an = 0 ∧ (Rl b (fun Y i => x = Y.inst (P.of Y.eff.ext) 0 i) ∨ ∀ w ∈ x.outs, Ans H b w)
  | (.is, A :: tx :: _) => Rl b (fun Y j => A = Y.eff.a j ∧ Val H b (.tx, Y.eff.args) tx) ∨ Ans H b A
  | (.dl, [g, cc]) => ∃ A a, Val H b (.g, A :: a) g ∧ ((∃ l, Val H b (.cc, l) cc ∧ ∃ ot ∈ l, ot ∈ b.ots) ∨ Ans H b A)
  | (.dr, [s, cc]) => Rl b (SIt H b s) ∨ ∃ l, Val H b (.cc, l) cc ∧ ∀ x ∈ l, Ans H b x
  | _ => True
inductive Tr (P : Rows) (H : Hash Nat) (b : Bx) : Nat → Prop | zero : Tr P H b 0
  | join (j u v) : (jt j, [u, v]) ∈ b.L → Tr P H b u → Tr P H b v → Tr P H b (H (jt j) [u, v])
  | leaf (c) : c ∈ b.L → Src P H b c → Tr P H b (c.val H)
local notation "TR" => Tr P H b
def Tk (H : Hash Nat) (b : Bx) (x : Nat × Nat) : Prop := Ans H b x.1 ∨ ∃ s a, Val H b (.lb, s :: a) x.2 ∧ Rl b (SIt H b s)
def Good (P : Rows) (H : Hash Nat) (b : Bx) : Prop := (∀ x ∈ b.toks, Tk H b x) ∧
  ∀ x ∈ b.outs, ∃ c ∈ b.L, x.2 = c.val H ∧ ∀ W a, c = (.it, [W, a]) → Tr P H b W
section
variable (g : Agree H H' b.L) (l : b.L ⊆ b'.L) (s : b.rel ⊆ b'.rel)
include g l
theorem Val.mono {c v} (h : Val H b c v) : Val H' b' c v := ⟨l h.1, (g c h.1).trans h.2⟩
theorem Ans.mono {v} (h : Ans H b v) : Ans H' b' v := by
  rcases List.mem_cons.1 h with rfl | h; · exact .head _
  obtain ⟨c, m, e⟩ := List.mem_map.1 h; exact .tail _ (List.mem_map.2 ⟨c, l m, (g c m).trans e⟩)
include s
omit g l in
theorem Rl.mono {p q} (f : ∀ Y j, p Y j → q Y j) (h : Rl b p) : Rl b' q :=
  let ⟨ρ, m, j, hj, e⟩ := h; ⟨ρ, s m, j, hj, f _ _ e⟩
theorem Tk.mono {x} (h : Tk H b x) : Tk H' b' x := h.imp (.mono g l) fun ⟨u, a, v, h⟩ =>
  ⟨u, a, v.mono g l, h.mono s fun _ _ ⟨t, a, x, y⟩ => ⟨t, a, x.mono g l, y.mono g l⟩⟩
variable (z : b.ots ⊆ b'.ots)
include z
theorem Src.mono {c} (h : Src P H b c) : Src P H' b' c := by
  unfold Src at h ⊢; split at h
  exacts [h, h, h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp (.mono s fun _ _ => id) fun h w m => (h w m).mono g l⟩,
    h.imp (.mono s fun _ _ h => ⟨h.1, h.2.mono g l⟩) (.mono g l),
    let ⟨A, a, v, h⟩ := h; ⟨A, a, v.mono g l, h.imp (fun ⟨k, v, t, m, q⟩ => ⟨k, v.mono g l, t, m, z q⟩) (.mono g l)⟩,
    h.imp (.mono s fun _ _ ⟨t, a, x, y⟩ => ⟨t, a, x.mono g l, y.mono g l⟩) fun ⟨k, v, h⟩ =>
      ⟨k, v.mono g l, fun x m => (h x m).mono g l⟩, h]
theorem Tr.mono {W} (h : TR W) : Tr P H' b' W := by
  induction h with
  | zero => exact .zero
  | join j u v m _ _ x y => exact (show H' _ _ = H _ _ from g _ m) ▸ .join j u v (l m) x y
  | leaf c m h => exact (show c.val H' = c.val H from g _ m) ▸ .leaf c (l m) (h.mono g l s z)
theorem Good.mono (o : ∀ x ∈ b'.outs, x ∈ b.outs ∨ ∃ c ∈ b.L, x.2 = c.val H ∧ ∀ W a, c = (.it, [W, a]) → TR W)
    (o' : ∀ x ∈ b'.toks, x ∈ b.toks ∨ Tk H b x) (h : Good P H b) : Good P H' b' :=
  ⟨fun x m => ((o' x m).elim (h.1 x) id).mono g l s, fun x m =>
  let ⟨c, m, e, t⟩ := (o x m).elim (h.2 x) id; ⟨c, l m, e.trans (g c m).symm, fun W a q => (t W a q).mono g l s z⟩⟩
end
theorem on_ag (L) : Agree H (on H L) L := fun _ m => if_pos m
theorem on_ag' (L) : Agree (on H L) H L := fun c m => (on_ag L c m).symm
theorem clean_ag {L} (g : Agree H H' L) (c : Clean H L) : Clean H' L :=
  ⟨fun x m y m' e => c.1 x m y m' ((g x m).symm.trans (e.trans (g y m'))), fun x m e => c.2 x m ((g x m).symm.trans e)⟩
theorem Tr.inv (C : Clean H b.L) {c} (m : c ∈ b.L) (t : TR (c.val H)) :
    Src P H b c ∨ ∃ j u v, c = (jt j, [u, v]) ∧ TR u ∧ TR v := by
  generalize e : c.val H = W at t
  cases t with
  | zero => exact absurd e (C.2 c m)
  | join j u v m' x y => exact .inr ⟨j, u, v, C.1 _ m _ m' e, x, y⟩
  | leaf c' m' h => exact .inl (C.1 _ m _ m' e ▸ h)
theorem Tr.split (C : Clean H b.L) {j u v} (m : (jt j, [u, v]) ∈ b.L) : TR (H (jt j) [u, v]) ↔ TR u ∧ TR v := by
  refine ⟨fun t => ?_, fun h => .join j u v m h.1 h.2⟩
  rcases t.inv C m with h | ⟨_, _, _, e, h⟩
  · cases j <;> exact h.elim
  · simp only [Prod.mk.injEq, List.cons.injEq] at e; rw [e.2.1, e.2.2.1]; exact h
theorem Tr.tree (C : Clean H b.L) : ∀ {n l}, treeCalls H .jn n l ⊆ b.L → l.length ≤ 2 ^ n →
    (TR (tree (H .jn) n l) ↔ ∀ x ∈ l, TR x)
  | _, [], _, _ => iff_of_true (by rw [PrunedLedger.tree]; exact .zero) nofun
  | 0, [_], _, _ => List.forall_mem_singleton.symm
  | 0, _ :: _ :: _, _, h => by simp at h
  | n + 1, x :: l, s, h => by
    have k := Tr.split (P := P) (j := true) C (s (.head _))
    have s := List.append_subset.1 (List.cons_subset.1 s).2
    rw [Tr.tree C s.1 (by simp), Tr.tree C s.2 (by rw [List.length_drop]; omega), ← List.forall_mem_append,
      List.take_append_drop] at k
    exact k
theorem Tr.chain (C : Clean H b.L) : ∀ {l W}, chainCalls H W l ⊆ b.L → (TR (chain H W l) ↔ TR W ∧ ∀ x ∈ l, TR x)
  | [], _, _ => by simp [M.chain]
  | _ :: _, _, s => by
    rw [M.chain, Tr.chain C (List.cons_subset.1 s).2, List.forall_mem_cons, ← and_assoc]
    exact and_congr_left' (Tr.split (j := false) C (s (.head _)))
theorem Tr.root (C : Clean H b.L) {l a} (s : rootCalls T H r l a ⊆ b.L) : TR (top H (words T H r l)) ↔
    ∀ Y ∈ l, ∀ c ∈ itemCalls T H r Y ++ drCalls H r Y, Src P H b c := by
  simp only [rootCalls, List.cons_append, List.cons_subset, List.append_subset] at s
  have : TR (top H (words T H r l)) ↔ ∀ x ∈ words T H r l, TR x := by
    have := s.2.1; generalize words T H r l = w at this
    unfold top; split
    exacts [List.forall_mem_singleton.symm, (Tr.chain C this).trans (and_iff_right .zero)]
  rw [this, words, List.forall_mem_flatMap]
  refine forall₂_congr fun Y m => ?_
  have w : wordCalls T H r Y ⊆ b.L := fun c q => s.2.2 (List.mem_flatMap.2 ⟨Y, m, q⟩)
  simp only [wordCalls, List.cons_append, List.cons_subset, List.append_subset] at w
  obtain ⟨-, ⟨⟨w1, w2⟩, w3⟩, -⟩ := w
  rw [List.forall_mem_cons, word, Tr.tree C w3 (le_trans (by simp [items, itemCalls, List.length_flatMap, Nat.mul_comm])
    (Nat.le_pow_clog (by decide) _)), items, ← List.forall_mem_append, ← List.map_append, List.forall_mem_map]
  refine forall₂_congr fun c q => ?_
  have mc := List.append_subset.2 ⟨w1, w2⟩ q
  refine ⟨fun t => (t.inv C mc).resolve_right ?_, .leaf c mc⟩
  rintro ⟨j, u, v, rfl, -⟩
  by_cases f : r.file = .Eo <;> cases j <;> simp [itemCalls, drCalls, jt, f] at q
theorem ans_of {c} (m : c ∈ b.L) : Ans H b (c.val H) := .tail _ (List.mem_map_of_mem m)
theorem pay_ans {P : Params} {x w sp} (v : VRest H P x w sp) (s : (w.calls P H x).tail ⊆ b.L) : ∀ y ∈ x.outs, Ans H b y := by
  obtain ⟨-, v2, v3, -, v5, v6, -⟩ := v
  simp only [Wit.calls, Opening.calls, List.cons_append, List.tail_cons, List.cons_subset, List.append_subset,
    List.nil_append] at s
  obtain ⟨-, -, -, a, -, c, ⟨⟨-, d⟩, e⟩, -⟩ := s
  simp only [Inst.outs, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨v2.2.2 ▸ ans_of a, v3.2 ▸ ans_of c, ?_, ?_⟩
  · rw [v6, List.forall_mem_map]; intro t m
    have e := fun c q => ans_of (H := H) (e (List.mem_flatMap.2 ⟨t, m, q⟩) : c ∈ b.L)
    cases t
    · exact ⟨e (.nf, _) (by simp [Act.calls, Full.calls]), e (.nf, _) (by simp [Act.calls, Full.calls]), nofun⟩
    · exact ⟨e (.cm, _) (by simp [Act.calls, Tri.calls, Act.tri]), e (.pad, _) (by simp [Act.calls]), nofun⟩
  · cases q : x.last with
    | none => nofun
    | some l =>
      rw [q] at d; exact List.forall_mem_singleton.2 (show Ans H b l.2 from (v5.2.2 l q).2.2.2 ▸ ans_of (d (.tail _ (.head _))))
theorem s1_ans {P : Params} {a : Au} {A j} (h : a.S1 P H A) (s : a.calls H r j ⊆ b.L) : Ans H b A :=
  h.2 ▸ ans_of (c := (.cell, _)) (s (by simp [Au.calls, Au.calls1]))
theorem Take.tr (g : Good P H b) (C : Clean H b.L) {t : Take} {tk} (k : t.Ok T H S' b.G r tk) (s : t.calls H r ⊆ b.L) (h : ∀ x ∈ tk, TR x) :
    ∀ x ∈ t.adds H, TR x := by
  cases t with
  | join j u v => exact List.forall_mem_singleton.2 (.join j u v (s (.head _)) (h _ k.1) (h _ k.2))
  | split j u v => simpa [Take.adds] using (Tr.split C (s (.head _))).1 (h _ k)
  | ok | grow => exact List.forall_mem_singleton.2 (.leaf _ (s (.head _)) trivial)
  | si A tx j Ap a t =>
    refine List.forall_mem_singleton.2 (.leaf _ (s (.head _)) (.inr (s1_ans (P := T.par r) (r := r) (j := j) ?_
      fun _ q => s (.tail _ (.tail _ (List.mem_append_left _ q))))))
    rcases k with k | k | k <;> exact k.2.1.1
  | dl A j Ap cc a => exact List.forall_mem_singleton.2 (.leaf _ (s (.head _)) ⟨_, _, ⟨s (.tail _ (.head _)), rfl⟩,
      .inr (s1_ans (r := r) (j := j) k.2.1 fun _ q => s (.tail _ (.tail _ (List.mem_append_left _ q))))⟩)
  | dr s' cc t =>
    refine List.forall_mem_singleton.2 (.leaf _ (s (.head _)) (or_iff_not_imp_left.2 fun n => ⟨_, ⟨s (.tail _ (.head _)), k.2.1.symm⟩,
      List.forall_mem_map.2 fun x m => ?_⟩))
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 m
    refine (g.1 (x.1, label H s' cc t.rw i) (of_decide_eq_true (k.2.2 (x, i) (List.mem_zipIdx_iff_getElem?.2 e)))).resolve_right
      fun ⟨u, a, v, q⟩ => ?_
    cases C.1 _ v.1 _ (s (.tail _ (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 (List.getElem?_eq_some_iff.1 e).1, rfl⟩)))) v.2
    exact n q
theorem Takes.tr (g : Good P H b) (C : Clean H b.L) {W} : ∀ {l tk}, Takes T H S' b.G r W l tk → l.flatMap (·.calls H r) ⊆ b.L →
    (∀ x ∈ tk, TR x) → TR W
  | [], _, k, _, h => h _ k
  | _ :: _, _, k, s, h => have s := List.append_subset.1 s
    Takes.tr g C k.2 s.2 (List.forall_mem_append.2 ⟨Take.tr g C k.1 s.1 h, h⟩)
theorem Good.get (g : Good P H b) (C : Clean H b.L) {W a} (m : (.it, [W, a]) ∈ b.L) (o : H .it [W, a] ∈ b.of r) : TR W := by
  obtain ⟨x, mx, e⟩ := List.mem_map.1 o
  obtain ⟨c, mc, e', t⟩ := g.2 x (List.mem_filter.1 mx).1
  exact t W a (C.1 _ mc _ m (e'.symm.trans e))
theorem word_calls {l a Y} (s : rootCalls T H r l a ⊆ b.L) (m : Y ∈ l) : (.tx, Y.eff.args) ∈ b.L ∧ (r.file = .Eo →
    ∀ j < Y.eff.c, (.g, [Y.eff.a j, j, Y.eff.prev j]) ∈ b.L ∧ (.is, [Y.eff.a j, Y.eff.tx H, j, Y.eff.prev j]) ∈ b.L) := by
  have w : wordCalls T H r Y ⊆ b.L := fun c q => s (List.mem_append_right _ (List.mem_flatMap.2 ⟨Y, m, q⟩))
  refine ⟨w (.head _), fun f j hj => ⟨?_, ?_⟩⟩ <;>
    exact w (List.mem_append_right _ (by rw [if_pos f]; exact List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by simp⟩))
theorem cc_mem {c} : ∀ {l}, c ∈ ccCalls l → ∃ u v, c = (.cc, [u, v]) ∧ u ∈ l
  | [], m | [_], m => nomatch m
  | a :: b :: l, m => (List.mem_cons.1 m).elim (⟨a, b, ·, .head _⟩) fun m =>
    let ⟨u, v, e, q⟩ := cc_mem m; ⟨u, v, e, .tail _ (.tail _ q)⟩
theorem Good.add (g : Good P H b) {v} (h : ∃ c ∈ b.L, v = c.val H ∧ ∀ W a, c = (.it, [W, a]) → TR W) :
    Good P H { b with outs := (r, v) :: b.outs } :=
  g.mono (b := b) (fun _ _ => rfl) (fun _ => id) (fun _ => id) (fun _ => id)
    (fun y m => (List.mem_cons.1 m).symm.imp_right fun q => by subst q; exact h) fun _ => .inl
theorem Good.step (g : Good P H b) (C : Clean H b.L) {s : Step} (c : s.calls T H dc r ⊆ b.L) (k : s.Ok T H S' b.G dc r (b.of r)) :
    Good P H { b with outs := (r, s.out H dc) :: b.outs } := by
  refine g.add ⟨_, c (.head _), rfl, fun W a e => ?_⟩
  replace c := (List.cons_subset.1 c).2
  cases s with
  | cache => cases e
  | pay x w sp o =>
    cases e
    exact .leaf _ (c (.head _)) ⟨{ x with an := 0 }, rfl, rfl, .inr (pay_ans (x := x) (by cases o <;> exact k.1)
      fun _ q => c (.tail _ (.tail _ (List.mem_append_left _ q))))⟩
  | node an kids l W' =>
    cases e
    have c := List.append_subset.1 c
    exact Takes.tr g C k.2 c.2 (List.forall_mem_cons.2 ⟨.zero, List.forall_mem_map.2 fun y m =>
      g.get C (c.1 (List.mem_flatMap.2 ⟨y, m, .head _⟩)) (k.1 y m).1⟩)
theorem Good.put (g : Good P H b) (C : Clean H b.L) (x) : Good P H (b.put P T S' dc H r x) := by
  unfold Bx.put; split
  swap; · exact g
  rename_i k
  cases x with
  | step s => exact g.step C (List.append_subset.1 k.1).1 k.2
  | token η ask lb => exact g.mono (b := b) (fun _ _ => rfl) (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => .inl) fun y m =>
      (List.mem_cons.1 m).symm.imp_right fun q => by subst q; exact .inl (ans_of (k.1 (.head _)))
  | given ρ j =>
    exact g.mono (b := b) (fun _ _ => rfl) (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => .inl) fun y m =>
      (List.mem_cons.1 m).symm.imp_right fun q => by
        subst q; exact .inr ⟨_, _, ⟨k.1 (.head _), rfl⟩, ρ, k.2.1, j, k.2.2.1, _, _, ⟨k.1 (.tail _ (.tail _ (.head _))), rfl⟩,
          k.1 (.tail _ (.head _)), rfl⟩
  | root ρ os =>
    have k1 := List.append_subset.1 k.1
    refine g.add ⟨_, k.1 (.head _), rfl, fun W a e => ?_⟩
    cases e
    obtain ⟨tx, eo⟩ := word_calls k1.1 (.head _)
    rw [Tr.root C k1.1, List.forall_mem_singleton, List.forall_mem_append, itemCalls, drCalls, List.forall_mem_flatMap]
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj := List.mem_range.1 hj
      refine List.forall_mem_cons.2 ⟨⟨_, rfl, rfl, .inl ⟨ρ, k.2.1, j, hj, by simp [Form.inst, chunk, Table.par, k.2.2.1]⟩⟩,
        List.forall_mem_singleton.2 ?_⟩
      split
      exacts [⟨_, _, ⟨(eo ‹_› j hj).1, rfl⟩, .inl (by
        obtain ⟨c, m, e⟩ := List.mem_map.1 (k.2.2.2.2 ‹_› j hj); obtain ⟨u, v, rfl, a⟩ := cc_mem m
        exact ⟨_, ⟨k1.2 m, e⟩, u, .head _, k.2.2.2.1 a⟩)⟩, .inl ⟨ρ, k.2.1, j, hj, rfl, tx, rfl⟩]
    · split
      exacts [List.forall_mem_map.2 fun j hj => have hj := List.mem_range.1 hj
        .inl ⟨ρ, k.2.1, j, hj, _, _, ⟨tx, rfl⟩, (eo ‹_› j hj).2, rfl⟩, nofun]
theorem put_L (x) : (b.put P T S' dc H r x).L = b.L ∧ (b.put P T S' dc H r x).rel = b.rel ∧ (b.put P T S' dc H r x).ots = b.ots := by
  unfold Bx.put; split <;> [split; skip] <;> exact ⟨rfl, rfl, rfl⟩
theorem Reach.good (h : Reach P T S' dc H b) (C : Clean H b.L) : Good P (on H b.L) b := by
  induction h with
  | init => exact ⟨nofun, nofun⟩
  | list D _ ih => exact (ih (C.mono (List.subset_append_right ..))).mono (fun c m => (on_ag _ c
      (List.mem_append_right _ m)).trans (on_ag' _ c m)) (List.subset_append_right ..) (fun _ => id) (fun _ => id) (fun _ => .inl) fun _ => .inl
  | put r x _ ih => rw [(put_L x).1] at C ⊢; exact (ih C).put (clean_ag (on_ag _) C) x
  | @rel b ρ _ ih => exact (ih C).mono (b := b) (fun _ _ => rfl) (fun _ => id) (fun _ => .tail _) (fun _ => id) (fun _ => .inl) fun _ => .inl
  | @ots b _ _ ih =>
    exact (ih C).mono (b := b) (fun _ _ => rfl) (fun _ => id) (fun _ => id) (List.subset_append_right ..) (fun _ => .inl) fun _ => .inl
theorem pair_inj : ∀ {a b : List (Nat × Nat)}, (a.flatMap fun p => [p.1, p.2]) = (b.flatMap fun p => [p.1, p.2]) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    rw [pair_inj h.2.2, Prod.ext h.1 h.2.1]
theorem body_eq {x y : Inst} (a : x.an = y.an) (b : x.body = y.body) : x = y := by
  obtain ⟨_, _, _, _, _, _, f, l⟩ := x; obtain ⟨_, _, _, _, _, _, f', l'⟩ := y
  simp only [Inst.body, List.cons_append, List.nil_append, List.cons.injEq] at b
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  simp only [Inst.mk.injEq]
  refine ⟨a, b1, b2, b3, b4, pair_inj b11, ?_, ?_⟩
  · cases f <;> cases f' <;> simp at b5 b6 b7 ⊢; omega
  · cases l <;> cases l' <;> simp at b8 b9 b10 ⊢; exact Prod.ext b9 b10
theorem at_ok (hT : T.Ok) (h) : (T.at h).Ok := by
  obtain ⟨r, m, z⟩ := hT.zero
  have : T.row h ∈ T.rows.filter (·.first ≤ h) := by
    have : r ∈ T.rows.filter (·.first ≤ h) := List.mem_filter.2 ⟨m, by simp [z]⟩
    rw [Table.row]; generalize T.rows.filter _ = l at this
    cases l with | nil => cases this | cons a l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons ..
  exact hT.par _ (List.mem_filter.1 this).1
variable {c : Cert} {ch : Chain} {x : Nat × Form}
theorem Stamped.src (g : Good P H b) (C : Clean H b.L) {h s Y} (k : Stamped T H b ch h s) (m : Y ∈ s.2) :
    ∀ c ∈ itemCalls T H (T.row h) Y ++ drCalls H (T.row h) Y, Src P H b c :=
  (Tr.root C k.2.1).1 (g.get C (k.2.1 (.head _)) k.2.2) Y m
theorem Derived.shape (hT : T.Ok) (d : Derived P T H b c ch) (m : x ∈ forms ch) :
    0 < x.2.eff.c ∧ x.2.pairs.length ≤ x.2.eff.c * (T.at x.1).C := by
  rcases d.2.2 x m with ⟨κ, -, k, -⟩ | ⟨k, -⟩
  · rw [k.2]; exact ⟨Nat.one_pos, Nat.zero_le _⟩
  · exact ⟨k.1.c_pos (at_ok hT _), k.1.le_cC (at_ok hT _)⟩
theorem Derived.cell (g : Good P H b) (C : Clean H b.L) (d : Derived P T H b c ch) (m : x ∈ forms ch) {j}
    (hj : j < x.2.eff.c) : Rl b (fun Y i => x.2.inst (T.at x.1) 0 j = Y.inst (P.of Y.eff.ext) 0 i) ∨ ∀ w ∈ (x.2.inst (T.at x.1) 0 j).outs, Ans H b w := by
  rcases d.2.2 x m with ⟨κ, -, k, s⟩ | ⟨-, s, -, ms, k⟩
  · have a := ans_of (H := H) (s (.head _)); have a' := ans_of (H := H) (s (.tail _ (.head _)))
    rw [k.2] at hj ⊢; obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    right; simpa [Inst.outs, Form.inst, mint, Eff.c, Eff.a, chunk, Call.val, Tri.cm] using And.intro a a'
  · obtain ⟨y, e, z, h⟩ := k.src g C ms _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, .head _⟩))
    rwa [body_eq (y := x.2.inst (T.at x.1) 0 j) z e] at h
theorem held (hP : P.Ok) (hT : T.Ok) (g : Good P H b) (C : Clean H b.L) (d : Derived P T H b c ch) {Hd}
    (R : Rels P b.rel Hd []) (no : ∀ w, Ans H b w → ¬ Hd w) (m : x ∈ forms ch)
    (tk : ∀ ot ∈ b.ots, Hd ot) (h : ∃ w ∈ x.2.eff.A ++ x.2.shows ++ [x.2.cms], Hd w) :
    Copy b x.2 := by
  have sh := d.shape hT m
  have R' : Rels P (b.rel.map fun ρ => (ρ.1, ρ.2.1, 0)) Hd ((List.range x.2.eff.c).map (x.2.inst (T.at x.1) 0)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [List.forall_mem_map]
    exacts [R.n1, R.det, R.same, R.hd, fun j hj => (d.cell g C m (List.mem_range.1 hj)).imp
      (fun ⟨ρ, a, i, hi, e⟩ => ⟨_, List.mem_map_of_mem a, i, hi, e⟩) fun h w q => no w (h w q)]
  obtain ⟨_, mr, k⟩ := ring_step hP R' sh.1 sh.2 (fun j hj => List.mem_map_of_mem (List.mem_range.2 hj)) h
  obtain ⟨ρ, mρ, rfl⟩ := List.mem_map.1 mr
  refine ⟨ρ, mρ, ?_, k.1, k.2.2.1, k.2.1, k.2.2.2.1, k.2.2.2.2.1⟩
  have c0 := (R.n1 ρ mρ).c_pos (hP.row _)
  have a0 : x.2.eff.a 0 = ρ.2.1.eff.a 0 := by simp only [Eff.a, k.1]
  have na : ¬ Ans H b (x.2.eff.a 0) := fun q => no _ q (a0 ▸ R.hd ρ mρ 0 c0)
  rcases d.2.2 x m with ⟨κ, -, e, s⟩ | ⟨-, s, -, ms, st⟩
  · exact absurd (by rw [e.2]; exact ans_of (s (.head _))) na
  obtain ⟨tx, eo⟩ := word_calls st.2.1 ms
  have fin : Rl b (fun Y j => x.2.eff.a 0 = Y.eff.a j ∧ Val H b (.tx, Y.eff.args) (x.2.eff.tx H)) →
      ∃ ρ' ∈ b.rel, ρ.1 = ρ'.1 ∧ x.2.eff = ρ'.2.1.eff :=
    fun ⟨ρ', m', j, hj, e, v⟩ => ⟨ρ', m', (R.det _ mρ _ m' 0 c0 j hj (a0.symm.trans e)).1,
      Eff.args_inj (Prod.mk.inj (C.1 _ tx _ v.1 v.2.symm)).2⟩
  have i := st.src g C ms _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨0, List.mem_range.2 sh.1, .tail _ (.head _)⟩))
  split at i
  swap; · exact fin (i.resolve_right na)
  rename_i f
  obtain ⟨A, a, v, i⟩ := i
  cases C.1 _ v.1 _ (eo f 0 sh.1).1 v.2
  obtain ⟨l', t1, ot, t3, t4⟩ := i.resolve_right na
  have dr := st.src g C ms (.dr, [x.2.eff.s H 0, x.2.eff.cc 0]) (List.mem_append_right _ (by
    rw [drCalls, if_pos f]; exact List.mem_map.2 ⟨0, List.mem_range.2 sh.1, rfl⟩))
  refine fin (Rl.mono (p := SIt H b (x.2.eff.s H 0)) (fun _ => id) (fun Y j ⟨t, a, u, v⟩ => ?_) (dr.elim id fun ⟨l, v, h⟩ => ?_))
  · have := C.1 _ v.1 _ (eo f 0 sh.1).2 v.2
    simp only [Prod.mk.injEq, List.cons.injEq] at this
    exact ⟨this.2.1.symm, this.2.2.1 ▸ u⟩
  · cases C.1 _ v.1 _ t1.1 (v.2.trans t1.2.symm)
    exact absurd (tk _ t4) (no _ (h ot t3))
end PrunedLedger.M
