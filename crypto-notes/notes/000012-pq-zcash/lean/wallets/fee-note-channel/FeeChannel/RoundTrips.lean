import FeeChannel.FeeNoteChannel
import LedgerRules.StaticMemoBinding
/-! The fee-note protocol by itself: round trips, what the check gives, the block reader. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {D : List (Call W)}
theorem hide_hide {n r k s p} : X.hide o n r k s (X.hide o n r k s p) = p := by simp [hide, Nat.xor_assoc]
theorem shut_shut (L : Law o X.toPS) {k cm e} : X.shut o k cm (X.shut o k cm e) = e := by simp [shut, Nat.xor_assoc, mask_mask L]
theorem read_box (L : Law o X.toPS) (g : GoF W) (j f) : X.read o P g.l j f (X.box o g) (X.cm o g, g.psi) = some { g with j, fat := f } := by
  simp only [read, box, shut_shut L]; exact Option.filter_eq_some_iff.2 ⟨rfl, Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 rfl))⟩
variable (L : Law o X.toPS) {b : Body W} {g : GoF W} {p : Nat} {k s : W} {a : AdF W} (pr : b.at p = some (X.cm o g, g.psi))
  (hK : g.l.K = F o (chi o k (X.fp o g.l.pk g.l.dg)) 2 [X.fp o g.l.pk g.l.dg])
include L pr
theorem thin_entry {m} {g0 : GoF W} (pm : X.prs b.toHd = some m) (e1 : m.bx = X.box o g) (e2 : m.p = X.hide o 2 7 g.l.K (b.A o) p) (e : g0.l = g.l) :
    X.thin o P g0 b = some { g with j := g0.j, fat := false } := by
  simp only [thin, pm, e, e1, e2, hide_hide, pr, Option.bind_eq_bind, Option.bind_some, read_box L]
include hK
omit pr in
theorem opn_entry {j} : X.opn o P g.l.pk g.l.dg (chi o k (X.fp o g.l.pk g.l.dg)) j (X.fatE o k s a g p) (X.cm o g, g.psi) = some { g with j, fat := true } := by
  simp only [opn, ← hK, fatE, L.xor]; exact read_box L g j true
theorem out_entry : X.out o P k b (X.fatE o k s a g p, s) = some { g with j := 0, fat := true } := by
  have := opn_entry (P := P) (s := s) (a := a) (p := p) (j := 0) L hK
  simp only [out, show (X.fatE o k s a g p).p' = X.hide o 2 2 k s p from rfl, hide_hide, pr, Option.bind_eq_bind, Option.bind_some,
    show (X.fatE o k s a g p).ov = X.mask o 5 [k, X.cm o g] [g.l.pk, g.l.dg] from rfl, mask_mask L]; exact this
theorem recv_entry {ik pkOf j} (ea : a = X.adr o ik (pkOf j) j) (e1 : a.pk = g.l.pk) (e2 : dg o a = g.l.dg) :
    X.recv o P ik pkOf b (X.fatE o k s a g p, s) (X.cls o ik j) = some { g with j, fat := true } ∨
    X.Fails (X.dk o ik j) (o.H DomainTagNumber.sm [k, X.fp o g.l.pk g.l.dg, X.cm o g]) := by
  refine (Decidable.em _).imp_left fun c => ?_
  have := opn_entry (P := P) (s := s) (a := a) (p := p) (j := j) L hK
  have a1 : X.tagKey o ik (X.cls o ik j) = a.tagKey := by rw [ea]; rfl
  have a2 : X.ek (X.dk o ik j) = a.ek := by rw [ea]; rfl
  have a3 : a.j = j := by rw [ea]; rfl
  rw [a2] at c
  generalize he : X.fatE o k s a g p = e at this
  have f1 : e.tau = X.tag o a.tagKey (X.cut 8 s) := he ▸ rfl
  have f2 : e.j = X.hide o 16 2 a.tagKey s a.j := he ▸ rfl
  have f3 : e.p = X.hide o 2 6 (X.enc a.ek (o.H DomainTagNumber.sm [k, X.fp o g.l.pk g.l.dg, X.cm o g])).2 s p := he ▸ rfl
  have f4 : e.y = (X.enc a.ek (o.H DomainTagNumber.sm [k, X.fp o g.l.pk g.l.dg, X.cm o g])).1 := he ▸ rfl
  have f5 := (congrArg Fat.u he).symm
  simp only [fatE] at f5
  simp only [recv, a1, f1, f2, f3, f4, f5, hide_hide, a3, ← ea, pr, c, L.xor, e1, e2, this, beq_self_eq_true, Bool.or_true, Bool.and_self, guard,
    ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
omit L pr hK
variable {fat : Body W → List (GoF W)} {l l' : List (Nat × Body W)}
theorem walk_snoc {b} : X.walk o P Hs fat (l ++ [b]) = X.step o P Hs fat (X.walk o P Hs fat l) b := by simp [walk]
/-- COPIES AGREE: the record of a prefix is a prefix of the record, and what is added belongs to later bodies -/
theorem walk_append : ∃ r, X.walk o P Hs fat (l ++ l') = X.walk o P Hs fat l ++ r ∧ ∀ x ∈ r, x.1 ∈ l' := by
  induction l' generalizing l with
  | nil => exact ⟨[], by simp, nofun⟩
  | cons b l' ih =>
    obtain ⟨r, e, h⟩ := ih (l := l ++ [b])
    exact ⟨_, by rw [append_cons, e, walk_snoc, step, append_assoc], forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => .head _, fun x m => .tail _ (h x m)⟩⟩
theorem walk_mono : X.walk o P Hs fat l ⊆ X.walk o P Hs fat (l ++ l') := by
  obtain ⟨_, e, _⟩ := walk_append (o := o) (P := P) (Hs := Hs) (X := X) (fat := fat) (l := l) (l' := l'); rw [e]; exact subset_append_left ..
theorem mem_step {s x b} : x ∈ X.step o P Hs fat s b ↔ x ∈ s ∨ x.1 = b ∧ (x.2 ∈ fat b.2 ∨ ∃ y ∈ s, X.hits o P Hs y b = true ∧ X.thin o P y.2 b.2 = some x.2) := by
  simp only [step, mem_append, mem_map, mem_filterMap, mem_filter, and_assoc]
  exact or_congr_right ⟨fun ⟨_, h, e⟩ => e ▸ ⟨rfl, h⟩, fun ⟨e, h⟩ => ⟨_, h, e ▸ rfl⟩⟩
variable (on : ∀ c, P.off c = false)
include on
theorem cks_cons {c l} : cks P (c :: l) = true ↔ c.2 = true ∧ cks P l = true := by simp [cks, on]
omit on in
theorem cks_nil : cks P [] = true := rfl
theorem line_some {ys au vr q m x r} (h : X.line o P ys au vr q m x = some r) : match r with
    | none => x.2 = (X.mine o vr q.hd m).2.2.1 ∧ x.1 = X.innN o P au vr x.1.psi 8 x.1.psi (X.mine o vr q.hd m).2.1
    | some g => ∃ y ∈ ys, g = X.go o au vr y x.1.psi ∧ x.1 = X.note o g ∧ X.entry o P au vr q m x.2 g y.how = true := by
  unfold line at h; dsimp only at h; split at h
  · next t => cases h; simpa using t
  · obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h2, e⟩ := Option.filter_eq_some_iff.1 h1
    exact ⟨y, mem_of_find?_eq_some h2, rfl, by simpa [on] using find?_some h2, e⟩
theorem chk_some {ys au vr q ls} (h : X.chk o P ys au vr q = some ls) : ∃ m l, X.prs q.hd = some m ∧ l.length = (q.outsAt P).length ∧
    (∀ x ∈ (q.outsAt P).zip l, X.line o P ys au vr q m x.1 = some x.2) ∧
    (∀ n, q.chg o P = some n → ∃ x ∈ (q.outsAt P).zip l, X.fee o P au vr q (X.mine o vr q.hd m).1 n x = true) ∧
    (q.hd.coin ≠ 0 → X.marked o (X.ck o vr) q.hd = true) ∧
    ls = l.map (X.face o) ++ (q.chg o P).toList.map fun n => ⟨zero o, zero o, false,
      ((q.outsAt P).zip l).any fun x => x.2.isNone && X.fee o P au vr q (X.mine o vr q.hd m).1 n x⟩ := by
  simp only [chk, cks_cons on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, mapM_zip, Option.pure_def, Option.some.injEq,
    Option.all_eq_true, any_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨m, a, l, ⟨b, c⟩, _, ⟨_, d, e, _⟩, f⟩ := h
  exact ⟨m, l, a, b, c, d, e.resolve_left, f.symm⟩
theorem read_some {l j f e p} (h : X.read o P l j f e p = some g) : g.l = l ∧ g.j = j ∧ g.fat = f ∧ (X.cm o g, g.psi) = p := by
  obtain ⟨⟨⟩, u⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨rfl, rfl, rfl, Prod.ext (by simpa [on] using u) rfl⟩
theorem thin_some {g0} (h : X.thin o P g0 b = some g) : g.l = g0.l ∧ g.j = g0.j ∧ g.fat = false ∧ (X.cm o g, g.psi) ∈ b.pairs := by
  simp only [thin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, a, h⟩ := h
  exact let ⟨u, v, w, e⟩ := read_some on h; ⟨u, v, w, e ▸ mem_of_getElem? a⟩
theorem recv_some {ik pkOf e i} (h : X.recv o P ik pkOf b e i = some g) : (X.cm o g, g.psi) ∈ b.pairs ∧ (g.l.pk = pkOf g.j ∧
    g.l.dg = dg o (X.adr o ik (pkOf g.j) g.j)) ∧ X.cls o ik g.j = i ∧ e.1.tau = X.tag o (X.tagKey o ik i) (X.cut 8 e.2) := by
  simp only [recv, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Bool.and_eq_true] at h
  obtain ⟨_, t, _, a, h⟩ := h
  obtain ⟨u, v, _, e⟩ := read_some on h
  rw [u, v]; exact ⟨e ▸ mem_of_getElem? a, ⟨rfl, rfl⟩, t.2, t.1⟩
theorem walk_sound {Q : Lnk W → Nat → Prop} (hf : ∀ b, ∀ g ∈ fat b, (X.cm o g, g.psi) ∈ b.pairs ∧ Q g.l g.j) :
    ∀ x ∈ X.walk o P Hs fat l, x.1 ∈ l ∧ (X.cm o x.2, x.2.psi) ∈ x.1.2.pairs ∧ Q x.2.l x.2.j := by
  rw [← reverse_reverse l]
  induction l.reverse with
  | nil => nofun
  | cons b r ih =>
    rw [reverse_cons, walk_snoc]
    intro x m
    obtain m | ⟨rfl, m | ⟨y, my, _, t⟩⟩ := mem_step.1 m
    · exact (ih x m).imp_left (mem_append_left _)
    · exact ⟨by simp, hf _ _ m⟩
    · obtain ⟨u, v, _, w⟩ := thin_some on t; exact ⟨by simp, w, u ▸ v ▸ (ih y my).2.2⟩
/-- a receipt is a mined pair and names one address of the account in full -/
theorem got_sound {au vr x} (m : x ∈ X.got o P Hs au vr l) : x.1 ∈ l ∧ (X.cm o x.2, x.2.psi) ∈ x.1.2.pairs ∧ x.2.l.pk = (X.pub o au vr x.2.j).pk o P ∧
    x.2.l.dg = dg o (X.adr o (X.ik o vr) ((X.pub o au vr x.2.j).pk o P) x.2.j) :=
  walk_sound on (Q := fun l j => l.pk = (X.pub o au vr j).pk o P ∧ l.dg = dg o (X.adr o (X.ik o vr) ((X.pub o au vr j).pk o P) j)) (fun _ _ m => by
    obtain ⟨_, _, m⟩ := mem_flatMap.1 m; obtain ⟨_, _, m⟩ := mem_filterMap.1 m
    exact let ⟨a, b, _⟩ := recv_some on m; ⟨a, b⟩) x m
end LedgerRules.ChainCircuits.FeePay
