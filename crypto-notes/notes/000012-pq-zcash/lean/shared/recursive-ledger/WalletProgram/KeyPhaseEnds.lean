import WalletProgram.KeyPhaseLiveness
/-! Ends of the key phase. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames hiding Env Host In Out step Kf
variable {N : Net} {E : ConsentProgram.Env} {L : Link N E} {U : Univ L.prog} {G : HushGames.Env N} {w z : World L.prog} {Φ : Fd U G} {h : WH L} {i : Nat} (Λ : LawsQ L U G)
theorem nodup_ed : ∀ (n) (l : List Nat), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => .nil
  | n + 1, a :: l, h => by rw [eraseDups_cons]; exact nodup_cons.2 ⟨by simp [mem_eraseDups], nodup_ed n _ (Nat.le_trans (length_filter_le ..) (by simpa using h))⟩
theorem full_range {J : List Nat} {n} (a : J.Nodup) (b : ∀ j ∈ J, j < n) (c : n ≤ J.length) : ∀ j < n, j ∈ J := fun j l => Decidable.byContradiction fun u => by
  have := nodup_le (b := range n) (nodup_cons.2 ⟨u, a⟩) (cons_subset.2 ⟨mem_range.2 l, fun x u => mem_range.2 (b x u)⟩); simp at this; omega
def key (s : L.prog.St) : Option E.K := s.2.s.core.map (·.k)
/-- no founding -/
def Fd.no : Fd U G := ⟨fun _ _ => False, fun _ => id, fun _ _ _ _ _ => nofun, fun _ _ _ => nofun⟩
def NoLie (w : World L.prog) (γ : Grp N) : Prop := ∀ r ∈ w.recs, r.lie = true → r.yes = true → ∀ a t n, r.scr ≠ some (.enrol γ.label a t n)
include Λ
theorem Iq.done (I : Iq w Φ none No) (a : w.hosts[i]? = some h) (b : 0 < h.beat) (x : h.grp = none ∨ h.file = true) {m p q} (o : m ∈ h.on) (u : h.who G m = some p) (r : Rq h.ks m q) : Gt h.ks m q.2 :=
  (((I i h a).2.2.2 _ _ (.inr (.inl ⟨rfl, rfl, ⟨b, x⟩, ne_nil_of_mem o⟩))).2 (x.imp_right .inl) m o p u q r).resolve_right fun y => y.elim (fun ⟨_, _, _, _, _, _, y⟩ => y.elim id (Nat.not_lt.2 stage_le)) id
/-- after a pass, a device that is on has its cards in -/
theorem Iq.card (I : Iq w Φ none No) (k : KWq U G w) (a : w.hosts[i]? = some h) (b : 0 < h.beat) {m p} (o : m ∈ h.on) (u : h.who G m = some p) :
    (h.grp = none → ∀ j < E.accts, ∃ d, (m, d) ∈ h.ks.cards ∧ (L.fn h.st.1).cdAcct d = j) ∧ (h.grp ≠ none → h.file = true ∨ h.ks.key.isSome → ∃ d, (m, d) ∈ h.ks.cards) := by
  have k := k.at a; have c := k.who Λ u; have s := (I i h a).1; refine ⟨fun e j l => I.done Λ a b (.inl e) o u (q := (_, .one j)) ⟨rfl, c.1, c.2.2.2 e, l⟩, fun e x => ?_⟩
  obtain ⟨γ, y⟩ := k.cases.resolve_left e; have kg := (k.gr y).1; have f := s.file (ne_nil_of_mem o) γ y; cases t : h.file
  · obtain ⟨_, x⟩ := Option.isSome_iff_exists.1 (x.resolve_left (by simp [t])); obtain ⟨r, x, -⟩ := kg.key _ x; have := (f.2 t).2 (by rw [x]; rfl)
    obtain ⟨J, j1, j2, j3⟩ := seen_nat (Q := (· < γ.mem.length)) kg.nd fun m u => let ⟨_, _, i, l, _, e, _⟩ := kg.seen m u; ⟨i, e, l⟩
    exact (s.kept m o p u).2 (j2 ▸ mem_map_of_mem (full_range j1 j3 (by simpa [j2] using this) m (kg.n.1 ▸ c.1)))
  · obtain ⟨r, x, -⟩ := f.1 t; exact I.done Λ a b (.inr t) o u (q := (_, .enrol r)) ⟨rfl, c.1, mt c.2.2.1 e, kg.ros r x⟩
theorem keys_in (p : Play U G w) (m : h ∈ w.hosts) (a : h.able G w = true) (n : 3 ≤ h.passes) (f : ∀ j ∈ h.grp, ∀ γ ∈ h.g G, h.file = false → AllOn G h → NoLie w γ → Φ.ok w j) : (key h.st).isSome := by
  obtain ⟨i, m⟩ := mem_iff_getElem?.1 m; have I := play_iq (Φ := Φ) Λ p; have kw := play_kw Λ p; have k := kw.at m; have b := (I i h m).1.num (by omega); have a := (Bool.and_eq_true_iff.1 a).2
  show h.ks.key.isSome; cases z : h.ks.key; rotate_left; rfl; exfalso; rcases k.cases with e | ⟨γ, e⟩
  · rw [(who_one e).1] at a; have := nodup_le (b := h.ks.cards.map fun x => (L.fn h.st.1).cdAcct x.2) nodup_range fun j u =>
      let ⟨_, x, y⟩ := (I.card Λ kw m b (by simpa using a) (((who_one e).2 0 _).2 ⟨rfl, rfl⟩)).1 e j (mem_range.1 u); mem_map.2 ⟨_, x, y⟩
    have c := (k.one e).cnt z; simp at this; exact absurd c (Nat.not_lt.2 this)
  rw [e] at a; simp only [Option.elim, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at a; generalize hJ : filter _ _ = J at a; have kg := (k.gr e).1; have wf := grp_wf Λ.wf (g_mem e)
  have nd : J.Nodup := hJ ▸ (nodup_ed _ _ (Nat.le_refl _)).filter _; have mj : ∀ j ∈ J, j ∈ h.on ∧ (h.who G j).isSome := fun j u => by simpa [← hJ, mem_eraseDups] using u
  have ne : h.grp ≠ none := fun x => nomatch e.symm.trans (who_one x).1
  cases t : h.file
  · obtain ⟨⟨a, -⟩, c⟩ := a.resolve_left fun x => by have := k.shn (by simpa [t] using x.1); rw [show h.st.2.s.ks.key = none from z] at this; cases this
    have al : AllOn G h := ⟨γ, e, fun j l => mj j (full_range nd (fun j u => let ⟨_, u⟩ := Option.isSome_iff_exists.1 (mj j u).2; kg.n.1 ▸ (k.who Λ u).1) (by omega) j l)⟩
    obtain ⟨j, x⟩ := Option.ne_none_iff_exists'.1 ne; have := (I i h m).2.1 (.inr (.inr ⟨j, x, f j x γ e t al fun r u l y _ _ _ s => by simpa [l, y, s] using all_eq_true.1 c r u⟩)) al
    have := stage_le (s := h.ks); simp [z] at *; omega
  · have c := kg.cnt z; have := kg.cards nd fun j u => let ⟨_, x⟩ := Option.isSome_iff_exists.1 (mj j u).2; (I.card Λ kw m b (mj j u).1 x).2 ne (.inl t)
    obtain ⟨r, x, -⟩ := ((I i h m).1.file (by rintro o; cases J; (simp at a; omega); simpa [o] using mj _ mem_cons_self) γ e).1 t; rw [show _ = some r from x] at c; simp at c; omega
theorem key_eq (p : Play U G w) : ∀ h ∈ w.snaps, ∀ g ∈ w.snaps, (h.own, h.grp, h.born) = (g.own, g.grp, g.born) → ∀ k ∈ key h.st, ∀ j ∈ key g.st, k = j := fun h a g b e k x j y => by
  have kw := play_kw Λ p; have c := kw.hs h (mem_append_right _ a); have d := kw.hs g (mem_append_right _ b); have wi := p.winv Λ.wf; simp only [Prod.mk.injEq] at e; have bn := (c.born.trans e.2.2).trans d.born.symm
  cases t : h.grp with
  | none =>
    have c1 := c.one t; have d1 := d.one (e.2.1 ▸ t); obtain ⟨l, l1, l2, -⟩ := c1.key k x; obtain ⟨l', l3, l4, -⟩ := d1.key j y; have sd := getElem?_eq_getElem c.own
    obtain ⟨_, r1, r2, -⟩ := Λ.Q.keys1 sd l1; have r2 := r2 l' (by rw [bn, e.1]; exact l3)
    unfold Link.fn at l2 l4; rw [c1.cfg.1, r1] at l2; rw [d1.cfg.1, ← bn, r2] at l4; exact Option.some.inj (l2.symm.trans l4)
  | some n =>
    obtain ⟨γ, g1, -, -, c⟩ := c.many n t; obtain ⟨_, g2, -, -, d⟩ := d.many n (e.2.1 ▸ t); cases g1.symm.trans g2
    obtain ⟨r, -, rfl, r1, _, _, r2, r3⟩ := c.key k x; obtain ⟨r', -, rfl, r4, _, _, r5, r6⟩ := d.key j y; unfold Link.fn at r3 r6 ⊢; rw [c.cfg] at r3 ⊢; rw [d.cfg, ← bn] at r6 ⊢
    exact (Λ.M γ (mem_of_getElem? g1)).keyR (r2.gave wi) (r5.gave wi) r3 r6 (Option.some.inj (r1.symm.trans r4))
variable (pc : 3 ≤ N.pace) (f : ∀ w, Play U G w → ∀ h ∈ w.hosts, ∀ j ∈ h.grp, ∀ γ ∈ h.g G, h.file = false → AllOn G h → NoLie w γ → Φ.ok w j)
include pc f
theorem keyed_of (p : Play U G w) : KeyedL G w key := ⟨fun h m a n => keys_in Λ p m a (Nat.le_trans pc n) (f w p h m), key_eq Λ p⟩
theorem roster_of (p : Play U G w) (m : h ∈ w.hosts) : liveR G w h := fun ⟨a, _, n, _⟩ => by
  have k := (keyed_of Λ pc f p).1 h m a n; obtain ⟨i, m⟩ := mem_iff_getElem?.1 m; cases e : h.grp; rfl
  obtain ⟨R, x⟩ := (play_iq (Φ := Φ) Λ p i h m).1.vault _ e k fun o => by simp [off_not Λ.wf o] at a
  exact Bool.or_eq_true_iff.2 (.inl (lookup_isSome_iff.2 ⟨_, x, by simp⟩))
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.keyed_of
#print axioms LedgerRules.ConsentProgram.roster_of
