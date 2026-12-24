import WalletProgram.OwnProverSigned
import WalletProgram.OnceProgramStep
import WalletProgram.ServerViewRestore
/-! Files of an act are kept only while one of them lives fin blocks below the tip. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Cfg Net HE)
section
variable {E : Env} {c : Ctx E} {s : State E}
def Lives (l : List E.Q) (n : Nat) : Prop := ∀ q ∈ l, ∃ y ∈ l, y.aid = q.aid ∧ (E.till y.plan = 0 ∨ n ≤ E.till y.plan) ∧ E.lives y.plan n = true
theorem tend_kp {k} : ∃ l, l ⊆ s.pend ∧ (tend c s k).1.rids = l.map (·.rid) ∧ Lives l (k.v.chain.length - E.fin) := by
  unfold tend; dsimp only; generalize ht : State.mk .. = u
  have a : Tr u.rids u ((side c u none).then fun s => each s.held s (fire c)) := side_tr.then fun _ => .each fun _ _ => fire_tr _
  have b := (a.then' (f := fun s => each s.pend s (care c)) (.each fun q m => care_tr (a.rids ▸ mem_map_of_mem m))).then (f := bal c) fun _ => .of rfl rfl rfl ⟨rfl, rfl⟩
  refine ⟨u.pend, ht ▸ filter_sublist.subset, b.rids, ?_⟩; subst ht; intro q m; obtain ⟨y, p, t⟩ := any_eq_true.1 (mem_filter.1 m).2; rw [Bool.and_eq_true] at t
  refine ⟨y, mem_filter.2 ⟨p, any_eq_true.2 ⟨y, p, by simp [t.2]⟩⟩, of_decide_eq_true t.1, ?_⟩; have := t.2
  simp only [View.keep, View.void, View.cut, length_drop, Nat.sub_sub_self (Nat.sub_le ..), Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at this
  exact ⟨by have := this.1.2; omega, this.2⟩
attribute [local irreducible] tend in
theorem chain_kp {i} (h : i.chain = true) : let r := (act c s i).1; r.core = s.core ∧ r.pend = s.pend ∨ ∃ l, l ⊆ s.pend ∧ r.rids = l.map (·.rid) ∧ ∀ k ∈ r.core, Lives l (k.v.chain.length - E.fin) := by
  have z {t k} (e : t.pend = s.pend) : ∃ l, l ⊆ s.pend ∧ (tend c t k).1.rids = l.map (·.rid) ∧ ∀ y ∈ (tend c t k).1.core, Lives l (y.v.chain.length - E.fin) := let ⟨l, a, b, d⟩ := tend_kp (c := c) (s := t) (k := k); ⟨l, e ▸ a, b, fun y u => by
    have := congrArg (·.2) (tend_mute (c := c) (s := t) (k := k)).pub; simp only [State.pub, Option.mem_def.1 u, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this; rwa [this.2.1]⟩
  cases i <;> cases h <;> unfold act <;> dsimp only <;> (split; exact .inl ⟨rfl, rfl⟩; unfold R.then; exact .inr (z (by rfl)))
end
variable {N : Net} {E : Env} {L : Link N E} {S : Read (N := N) (E := E)} {U : Univ L.prog} {G : HushGames.Env N} (Λ : Laws L S U G) {w : World L.prog} {V V' : List E.I} {g : Cfg N} {e : HE L.prog} {h0 b b' : Host L g} {x i hs sg c nw}
def Kp (h : Host L g) : Prop := ∀ k ∈ h.s.sig.kv, k.2.2.1 ≠ 0 → ∀ f ∈ h.s.sig.pl, ∃ y ∈ h.s.sig.pl, y.2.1 = f.2.1 ∧ Alive y.2.2 (k.2.1.chain.length - E.fin)
include Λ
theorem Alive.sub {p : E.P} {l} (a : Alive p l) (n) : Alive p (l - n) := by
  refine ⟨by have := a.1; omega, ?_⟩; induction n with | zero => exact a.2 | succ n i => ?_
  by_cases e : l ≤ n; rwa [show l - (n + 1) = l - n by omega]; exact Λ.P.lives _ _ (by rwa [show l - (n + 1) + 1 = l - n by omega])
theorem Kp.run (m : M S U G w e b V) (a : Al h0 nw b x i hs sg) (μ : Mic S U G w e b V c i b' V') (h : Kp b) : Kp b' := fun k u tm f t => by
  cases z : b.s.sig.kv; exact absurd (μ.cold z k u) tm
  have nn : (wk c b.s).core ≠ none := fun t => nomatch (kv_none.2 t).symm.trans (μ.kv.trans z)
  have nw (s) (t : s ∈ b'.s.sig.pl) := (μ.st.news nn s (μ.sig ▸ t)).imp_left (wk_pl.1 ▸ ·)
  by_cases ch : i.chain = true
  · have np (s) (t : s ∈ b'.s.sig.pl) : s ∈ b.s.sig.pl := (nw s t).resolve_right fun ⟨_, _, _, o, _⟩ => by obtain ⟨_, _, _, _, _, _, _, o⟩ := μ.plan a o; exact a.chain ch _ _ _ _ o
    obtain ⟨_, _, sb, -⟩ := step_beat (c := c) (s := b.s) (i := i); have sg : b'.s.sig = (act c (wk c b.s) i).1.sig := μ.sig.trans (by rw [sb]; rfl)
    rcases chain_kp (c := c) (s := wk c b.s) ch with ⟨p, q⟩ | ⟨l, p, q, r⟩
    · have e1 : b'.s.sig.kv = b.s.sig.kv := by rw [sg, ← μ.kv]; simp only [State.sig, p]
      have e2 : b'.s.sig.pl = b.s.sig.pl := by rw [sg]; exact (congrArg (map _) q).trans wk_pl.1
      exact e2 ▸ h k (e1 ▸ u) tm f (e2 ▸ t)
    · have e : b'.s.sig.pl.map (·.1) = l.map (·.rid) := by rw [sg, ← q]; simp only [State.sig, State.rids, map_map]; rfl
      rw [sg] at u; obtain ⟨k0, ck, rfl⟩ := Option.map_eq_some_iff.1 u; obtain ⟨q0, q1, q2⟩ := mem_map.1 (e ▸ mem_map_of_mem t); cases m.inv.sig.fn _ (mem_wk (p q1)) _ (np _ t) q2
      obtain ⟨y, y1, y2, y3⟩ := r k0 ck q0 q1; obtain ⟨o, o1, o2⟩ := mem_map.1 (e.symm ▸ mem_map_of_mem y1 : y.rid ∈ _); cases m.inv.sig.fn _ (np _ o1) _ (mem_wk (p y1)) o2; exact ⟨_, o1, y2, y3⟩
  obtain ⟨_, u', -, ⟨rfl, -⟩ | mv⟩ := μ.key a.no.1 _ z; rotate_left; exact absurd mv.1 ch
  cases u.symm.trans u'; rcases nw f t with o | ⟨_, _, q, -, rfl, _, _, _, o⟩
  · obtain ⟨y, y1, y2⟩ := h k z tm f o; obtain ⟨q, s', rfl⟩ := wk_mem (c := c) y1; exact ⟨_, μ.sig ▸ (μ.st.keeps nn q s').resolve_right (ch ·.1), y2⟩
  · obtain ⟨k1, q', _, _, op, hq, er, -, -, du, -⟩ := (μ.st.outs _ o).resolve_right id; cases op.2.1.symm.trans (μ.sig ▸ u); have e5 : q.id = q'.id := (μ.st.inv.sig.fn _ hq.1.1 _ (μ.sig ▸ t) er).symm; rw [e5] at t ⊢
    simp only [View.due, View.void, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at du
    exact ⟨_, t, rfl, Alive.sub Λ ⟨du.2.1.2.imp Decidable.not_not.1 Nat.le_of_not_lt, du.2.2⟩ _⟩
end LedgerRules.ConsentProgram
