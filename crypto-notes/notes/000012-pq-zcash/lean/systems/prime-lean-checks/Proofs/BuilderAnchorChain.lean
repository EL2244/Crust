import Proofs.ArchiveEpochs
import LedgerSpec.BuilderHistory
/-! The anchor chain of the history with builders. -/
namespace PrimeDesign.BuilderHist
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk}
/-- a has absorbed the stamps P, newest first, and lies in epoch e; a crossing follows all stamps of its epoch. -/
inductive Pos (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) : W → Nat → List Sp → Prop
  | gen {a} : Hs E C .ep [0, num 0] a → Pos c E C B a 0 []
  | st {a e P x a'} : Pos c E C B a e P → Real B x → c.ep x.1 = e → Hs E C .st [a, num e, x.2.1] a' → Pos c E C B a' e (x :: P)
  | ep {a e P a'} : Pos c E C B a e P → (∀ x, Real B x → x ∈ P ∨ e < c.ep x.1) → e + 1 < 2 ^ 256 → Hs E C .ep [a, num (e + 1)] a' → Pos c E C B a' (e + 1) P
def At (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) (a : W) (l e : Nat) : Prop := ∃ P, Pos c E C B a e P ∧ ∀ x ∈ P, x.1 < l
theorem Pos.lt {a e P} (p : Pos c E C B a e P) : e < 2 ^ 256 := by
  induction p with
  | gen => omega
  | st _ _ _ _ ih => exact ih
  | ep _ _ h1 => exact h1
theorem Pos.le {a e P} (p : Pos c E C B a e P) : ∀ x ∈ P, c.ep x.1 ≤ e := by
  induction p with
  | gen => simp
  | st _ _ h1 _ ih => intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exact Nat.le_of_eq h1; exact ih y hy
  | ep _ _ _ _ ih => intro y hy; exact Nat.le_succ_of_le (ih y hy)
theorem Pos.inv_st (G : Good E C) {a a' n e e' P'} (p : Pos c E C B a' e' P') (h1 : Hs E C .st [a, num e, n] a') (he : e < 2 ^ 256) :
    e' = e ∧ ∃ x P, P' = x :: P ∧ Pos c E C B a e P ∧ Real B x ∧ c.ep x.1 = e ∧ x.2.1 = n := by
  cases p with
  | gen h2 => cases (G.hs h1 h2).1
  | ep _ _ _ h2 => cases (G.hs h1 h2).1
  | st q r s h2 =>
    have := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, e1, rfl⟩ := this
    obtain rfl := num_inj he q.lt e1
    exact ⟨rfl, _, _, rfl, q, r, s, rfl⟩
theorem Pos.inv_ep (G : Good E C) {a a' e e' P} (p : Pos c E C B a' e' P) (h1 : Hs E C .ep [a, num e] a') (he : e < 2 ^ 256) :
    e' = e ∧ (∀ x ∈ P, c.ep x.1 < e) ∧ ∀ f, e = f + 1 → Pos c E C B a f P ∧ ∀ x, Real B x → x ∈ P ∨ f < c.ep x.1 := by
  cases p with
  | st _ _ _ h2 => cases (G.hs h1 h2).1
  | gen h2 =>
    have := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, this⟩ := this
    obtain rfl : e = 0 := num_inj he (by omega) this
    exact ⟨rfl, by simp, fun f hf => by omega⟩
  | ep q r s h2 =>
    have := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, e1⟩ := this
    obtain rfl := num_inj he s e1
    exact ⟨rfl, fun x hx => Nat.lt_succ_of_le (q.le x hx), fun f hf => by obtain rfl : _ = f := Nat.succ.inj hf; exact ⟨q, r⟩⟩
theorem At.mono {a l l' e} (h1 : At c E C B a l e) (hl : l ≤ l') : At c E C B a l' e :=
  let ⟨P, p, q⟩ := h1; ⟨P, p, fun x hx => Nat.lt_of_lt_of_le (q x hx) hl⟩
theorem fold_pos {t : Nat} : ∀ {l : List (W × List W)} {a a' P}, (∀ x ∈ l, Real B (t, x)) → Pos c E C B a (c.ep t) P →
    Ok E C (l.foldlM (fun a x => h .st [a, num (c.ep t), x.1]) a) a' → ∃ Q, Pos c E C B a' (c.ep t) Q ∧ ∀ x, x ∈ Q ↔ x ∈ P ∨ (x.1 = t ∧ x.2 ∈ l)
  | [], a, a', P, _, p, h1 => by simp only [ok_foldlM_nil] at h1; subst h1; exact ⟨P, p, by simp⟩
  | y :: l, a, a', P, hr, p, h1 => by
    simp only [ok_foldlM_cons, ok_h] at h1
    obtain ⟨b, h2, h3⟩ := h1
    obtain ⟨Q, q, hq⟩ := fold_pos (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (p.st (x := (t, y)) (hr y (List.mem_cons_self ..)) rfl h2) h3
    refine ⟨Q, q, fun x => ?_⟩
    rw [hq]; obtain ⟨x1, x2⟩ := x; simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ((⟨u, v⟩ | u) | ⟨u, v⟩); exact .inr ⟨u, .inl v⟩; exact .inl u; exact .inr ⟨u, .inr v⟩
    · rintro (u | ⟨u, v | v⟩); exact .inl (.inr u); exact .inl (.inl ⟨u, v⟩); exact .inr ⟨u, v⟩
def Keep (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) (l : Nat) (s : St) : Prop :=
  (∃ P, Pos c E C B s.1 (c.ep l) P ∧ ∀ x, x ∈ P ↔ Real B x ∧ x.1 < l) ∧ ∀ y ∈ s.2, At c E C B y.2 l y.1 ∧ y.1 ≤ c.ep l
theorem keep_init {s : St} (h1 : Ok E C (h .ep [0, num 0] >>= fun a => pure ((a, [(0, a)]) : St)) s) : Keep c E C B 0 s := by
  simp only [ok_bind, ok_h, ok_pure] at h1
  obtain ⟨a, h1, rfl⟩ := h1
  have z : c.ep 0 = 0 := by simp [Cfg.ep]
  refine ⟨⟨[], by rw [z]; exact Pos.gen h1, by simp⟩, fun y hy => ?_⟩
  obtain rfl := List.mem_singleton.mp hy
  exact ⟨⟨[], .gen h1, by simp⟩, Nat.le_of_eq z.symm⟩
theorem keep_tick {l : Nat} {s s' : St} {b : Blk} (hb : B[l]? = some b) (hl : l < 2 ^ 32) (k : Keep c E C B l s) (h1 : Ok E C (tick c s l b) s') :
    Keep c E C B (l + 1) s' := by
  obtain ⟨⟨P, p, hP⟩, hs⟩ := k
  simp only [tick, ok_bind, ok_pure, ok_ite, ok_h] at h1
  obtain ⟨a1, h1, a0, h0, rfl⟩ := h1
  have e1 : c.ep (l + 1) ≤ c.ep l + 1 := ep_step (c := c) (l + 1)
  have e3 := ep_le (c := c) l
  have e4 : c.ep l ≤ c.ep (l + 1) := ep_mono (Nat.le_succ l)
  obtain ⟨Q, q, hQ⟩ := fold_pos (fun x hx => ⟨b, hb, hx⟩) p h1
  have hQ' : ∀ x, x ∈ Q ↔ Real B x ∧ x.1 < l + 1 := fun x => by
    rw [hQ, hP]
    constructor
    · rintro (⟨u, v⟩ | ⟨u, v⟩); exact ⟨u, by omega⟩; exact ⟨⟨b, u ▸ hb, v⟩, by omega⟩
    · rintro ⟨u, v⟩
      rcases Nat.lt_or_ge x.1 l with w | w
      · exact .inl ⟨u, w⟩
      · have e : x.1 = l := by omega
        obtain ⟨b', u1, u2⟩ := u
        rw [e, hb] at u1; cases u1; exact .inr ⟨e, u2⟩
  have p0 : Pos c E C B a0 (c.ep (l + 1)) Q := by
    rcases h0 with ⟨u, h0⟩ | ⟨u, rfl⟩
    · have e : c.ep (l + 1) = c.ep l + 1 := by omega
      rw [e] at h0 ⊢
      refine q.ep (fun x hx => ?_) (by omega) h0
      rcases Nat.lt_or_ge x.1 (l + 1) with v | v
      · exact .inl ((hQ' x).mpr ⟨hx, v⟩)
      · have := ep_mono (c := c) v; exact .inr (by omega)
    · have e : c.ep (l + 1) = c.ep l := by omega
      rw [e]; exact q
  refine ⟨⟨Q, p0, hQ'⟩, ?_⟩
  simp only [List.mem_cons]
  rintro y (rfl | rfl | hy)
  · exact ⟨⟨Q, p0, fun x hx => ((hQ' x).mp hx).2⟩, Nat.le_refl _⟩
  · exact ⟨⟨Q, q, fun x hx => ((hQ' x).mp hx).2⟩, e4⟩
  · exact ⟨(hs y hy).1.mono (Nat.le_succ _), Nat.le_trans (hs y hy).2 e4⟩
theorem run_pos {B0 : List Blk} {s : (histBuilder c).St} (r : Run c (histBuilder c) E C B0 s) : B0 <+: B → Keep c E C B B0.length s := by
  induction r with
  | nil h1 => exact fun _ => keep_init h1
  | @snoc B0 s b s' _ hl _ h1 ih =>
    intro hp
    rw [List.length_append]
    exact keep_tick (by obtain ⟨R, rfl⟩ := hp; simp) hl (ih ((List.prefix_append _ _).trans hp)) h1
end PrimeDesign.BuilderHist
