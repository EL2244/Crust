import Vrf.Core.Proof.Logs
import Vrf.Core.Proof.Lifts
/-! # δ gives pseudorandomness -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common Vrf.Core.System
open scoped ENNReal
variable {Q β : Type} {R : Q → Type} {S : System Q R} (μ : S.Entry → PMF S.Out)

/-- The hosts, on their spelled-out states. -/
def ah (b : Bool) : (x : Q ⊕ S.Ask ⊕ S.Entry) → S.Log × S.Drawn → Prog _ (Two R S.Reply) (S.Tests x × S.Log × S.Drawn) :=
  (S.answers μ b).host
theorem ah_inl (b x s) : ah μ b (.inl x) s = (·, s) <$> call (R := Two R S.Reply) (.inl x) := rfl
theorem ah_ask (b c s) : ah μ b (.inr (.inl c)) s = (fun r => (r, S.note c r s.1, s.2)) <$> call (R := Two R S.Reply) (.inr c) := rfl
theorem ah_test (b e s) : ah μ b (.inr (.inr e)) s = call (R := Two R S.Reply) (.inr (.output e)) >>= fun y =>
    if b ∨ y = none then pure (y, s.1, insert e s.2.1, s.2.2) else
      (fun u => (some u, s.1, insert e s.2.1, Function.update s.2.2 e (some u))) <$> (s.2.2 e).elim (sample (μ e)) pure := rfl
def bh (S : System Q R) : (x : Q ⊕ S.Ask) → S.Pub × S.σ → Prog Q R (Two R S.Reply x × S.Pub × S.σ) := S.bare.host
theorem test_eq (b : Bool) (A : S.Tester) : (S.test μ b).run A () = S.bare.run ((S.answers μ b).run A) () := by
  rw [run_run]
  refine (bind_map_left _ _ _).trans (.trans (bind_congr fun y => ?_) (bind_map_left _ _ _).symm)
  refine .trans ?_ (congrArg (· >>= fun r => pure (r.1 ∧ ∀ e ∈ r.2.1.2.1, Fresh r.2.1.1 e)) (serve_abs (fun s : S.State × S.Drawn => ((s.1.2.2, s.2), s.1.1, s.1.2.1))
    (h := S.tested μ b) (h' := nest (ah μ b) (bh S)) (fun x s => ?_) (A y.1) ((y.1, y.2, []), ∅, fun _ => none)))
  · rw [bind_map_left]; rfl
  · rcases x with x | c | e
    · rfl
    · cases c <;> simp only [tested, host, note, nest, ah_ask, serve_map, serve_call, Functor.map_map, bh, bare]
    · simp only [tested, nest, ah_test, serve_seq, serve_call, _root_.map_bind, bind_map_left, bh, bare]
      refine bind_congr fun y => ?_
      split
      · rfl
      · cases s.2.2 e <;> rfl

variable (M : S.Sim) (E : Env Q R)
/-- The table of the world with true outputs holds at challenged entries what the other world drew for them. -/
def Tabs (C : Set S.Entry) (U : S.Entry → Option S.Out) (H : S.Entry → Prop) (T T' : Tab (Two M.V fun _ : S.Entry => S.Out)) : Prop :=
  (∀ z, T (.inl z) = T' (.inl z)) ∧ ∀ e, (e ∈ C → T (.inr e) = U e) ∧
    (e ∉ C → T (.inr e) = T' (.inr e) ∧ U e = none ∧ (T (.inr e) ≠ none → H e))
variable {M}
theorem Tabs.mono {C U H H' T T'} (t : Tabs M C U H T T') (h : ∀ e, H e → H' e) : Tabs M C U H' T T' :=
  ⟨t.1, fun e => ⟨(t.2 e).1, fun n => ⟨((t.2 e).2 n).1, ((t.2 e).2 n).2.1, fun u => h e (((t.2 e).2 n).2.2 u)⟩⟩⟩
theorem Tabs.side {C U H T T'} (t : Tabs M C U H T T') (z v) :
    Tabs M C U H (@Function.update _ _ (dec _) T (.inl z) v) (@Function.update _ _ (dec _) T' (.inl z) v) := by
  refine ⟨fun y => ?_, fun e => by simpa only [up_ne Sum.inr_ne_inl] using t.2 e⟩
  by_cases h : y = z
  · subst h; simp only [up_self]
  · simpa only [up_ne (Sum.inl_injective.ne h)] using t.1 y
theorem Tabs.entry {C U H T T'} (t : Tabs M C U H T T') {e} (n : e ∉ C) (h : H e) (v) :
    Tabs M C U H (@Function.update _ _ (dec _) T (.inr e) v) (@Function.update _ _ (dec _) T' (.inr e) v) := by
  refine ⟨fun y => by simpa only [up_ne Sum.inl_ne_inr] using t.1 y, fun e' => ?_⟩
  by_cases q : e' = e
  · subst q; simp only [up_self]; exact ⟨fun m => absurd m n, fun _ => ⟨trivial, ((t.2 e').2 n).2.1, fun _ => h⟩⟩
  · simpa only [up_ne (Sum.inr_injective.ne q)] using t.2 e'
theorem Tabs.at {C U H T T'} (t : Tabs M C U H T T') {e} (h : ¬ H e) : T (.inr e) = U e := by
  by_cases n : e ∈ C
  · exact (t.2 e).1 n
  · exact (not_not.1 (mt ((t.2 e).2 n).2.2 h)).trans ((t.2 e).2 n).2.1.symm
theorem Tabs.named {C U H T T'} (t : Tabs M C U H T T') {e} (h : ¬ H e) : Tabs M (insert e C) U H T T' :=
  ⟨t.1, fun e' => ⟨fun m => m.elim (fun q => q ▸ t.at h) (t.2 e').1, fun n => (t.2 e').2 fun m => n (.inr m)⟩⟩
theorem Tabs.drawn {C U H T T'} (t : Tabs M C U H T T') {e} (m : e ∈ C) (v w) : Tabs M C (Function.update U e v) H
    (@Function.update _ _ (dec _) T (.inr e) v) (@Function.update _ _ (dec _) T' (.inr e) w) := by
  refine ⟨fun y => by simpa only [up_ne Sum.inl_ne_inr] using t.1 y, fun e' => ?_⟩
  by_cases q : e' = e
  · subst q; simp only [up_self]; exact ⟨fun _ => trivial, fun n => absurd m n⟩
  · simpa only [up_ne (Sum.inr_injective.ne q), up_ne q] using t.2 e'

def nu (M : S.Sim) : (z : M.Z ⊕ S.Entry) → PMF (Two M.V (fun _ : S.Entry => S.Out) z) := (M.game μ).ν
abbrev G := priv E (nu μ M)
def mh (M : S.Sim) : (x : Q ⊕ S.Ask) → M.τ × List (S.Act × Bool) → M.Below (Two R S.Reply x × M.τ × List (S.Act × Bool)) :=
  (M.game μ).host
theorem mh_inl (x s) : mh μ M (.inl x) s = (fun r => (r.1, r.2, s.2)) <$> M.under s.2 (M.oracle x s.1) := rfl
theorem mh_output (e s) : mh μ M (.inr (.output e)) s = M.under s.2 (M.defined e s.1) >>= fun d => if d then
    (fun y => (some y, s)) <$> call (R := Two R (Two M.V fun _ => S.Out)) (.inr (.inr e)) else pure (none, s) := rfl
theorem mh_act (a s) : mh μ M (.inr (.act a)) s = M.under s.2 (M.agrees a s.1) >>= fun b =>
    M.under ((a, b.1) :: s.2) (M.act a b.1 b.2) >>= fun r => pure (r.1, r.2, (a, b.1) :: s.2) := rfl
theorem mh_peek (p s) : mh μ M (.inr (.peek p)) s = (·, s) <$> M.under s.2 (M.peek p s.1) := rfl
theorem under_tied {C U H l} (hC : ∀ e ∈ C, ¬ Opened l e) (hH : ∀ e, Opened l e → H e) {P : β → Prop} {p : S.Reads M.V β}
    (hp : Leaves P p) {s T T'} (t : Tabs M C U H T T') :
    Tied (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ r.2.1 = r'.2.1 ∧ Tabs M C U H r.2.2 r'.2.2) (fun _ => False) (fun _ => False)
      (lawWith (G μ E) (M.under l p) (s, T)) (lawWith (G μ E) (M.under l p) (s, T')) := by
  rw [Sim.under, lawWith_via, lawWith_via]
  refine Tied.run (Rel := fun u u' : E.σ × Tab _ => u.1 = u'.1 ∧ Tabs M C U H u.2 u'.2) (B := fun _ => False) (B' := fun _ => False)
    (fun x u u' r => ?_) (fun _ _ => False.elim) (fun _ _ => False.elim) hp ⟨rfl, t⟩
  obtain ⟨s, T⟩ := u; obtain ⟨s', T'⟩ := u'; dsimp only at r; obtain ⟨rfl, t⟩ := r
  rcases x with (x | z) | e
  · simp only [lawWith_call, priv_inl]; exact .same _ fun _ => ⟨rfl, rfl, t⟩
  · simp only [lawWith_call, priv_inr]; rw [← t.1 z]; exact .same _ fun v => ⟨rfl, rfl, t.side z _⟩
  · by_cases o : Opened l e
    · have n : e ∉ C := fun m => hC e m o
      simp only [if_pos o, lawWith_map, lawWith_call, priv_inr, PMF.map_comp]
      rw [← ((t.2 e).2 n).1]; exact .same _ fun v => ⟨rfl, rfl, t.entry n (hH e o) _⟩
    · simp only [if_neg o]; exact .pure ⟨rfl, rfl, t⟩

abbrev St := ((S.Log × S.Drawn) × M.τ × List (S.Act × Bool)) × E.σ × Tab (Two M.V fun _ : S.Entry => S.Out)
def Spoilt (s : S.Log × S.Drawn) : Prop := ∃ e ∈ s.2.1, ¬ Fresh s.1 e
def Good (u u' : St (M := M) E) : Prop := u.1.1.1 = u'.1.1.1 ∧ u.1.1.2.1 = u'.1.1.2.1 ∧ u.1.2 = u'.1.2 ∧ u.2.1 = u'.2.1 ∧
  acts u.1.1.1 = u.1.2.2 ∧ ¬ Spoilt u.1.1 ∧ Tabs M u.1.1.2.1 u'.1.1.2.2 (¬ Fresh u.1.1.1 ·) u.2.2 u'.2.2
/-- The tester's reduction and the ideal game as one host. -/
abbrev J (b : Bool) := nest (ah μ b) (mh μ M)
theorem answers_grows (b x s) : Leaves (fun r => (∀ e ∈ s.2.1, e ∈ r.2.2.1) ∧ (∀ e, Fresh r.2.1 e → Fresh s.1 e) ∧
    (∀ e, x = .inr (.inr e) → e ∈ r.2.2.1) ∧ ∀ e, x = .inr (.inl (.output e)) → ¬ Fresh r.2.1 e) (ah μ b x s) := by
  rcases x with x | c | e
  · exact Hop.leaves_map _ fun _ => ⟨fun _ => id, fun _ => id, nofun, nofun⟩
  · exact Hop.leaves_map _ fun _ => ⟨fun _ => id, fun _ => fresh_note, nofun, fun e q => by
      cases q; exact fun f => (fresh_output.1 f).2 rfl⟩
  · refine Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_
    split
    · exact ⟨fun _ => .inr, fun _ => id, fun _ q => by cases q; exact .inl rfl, nofun⟩
    · exact Hop.leaves_map _ fun _ => ⟨fun _ => .inr, fun _ => id, fun _ q => by cases q; exact .inl rfl, nofun⟩
theorem J_spoilt {b x} {u : St (M := M) E} (h : ∀ s : S.Log × S.Drawn, (∀ e ∈ u.1.1.2.1, e ∈ s.2.1) ∧ (∀ e, Fresh s.1 e → Fresh u.1.1.1 e) ∧
    (∀ e, x = .inr (.inr e) → e ∈ s.2.1) ∧ (∀ e, x = .inr (.inl (.output e)) → ¬ Fresh s.1 e) → Spoilt s) :
    ∀ r ∈ (under (G μ E) (J μ b) x u).support, Spoilt r.2.1.1 :=
  under_leaves (k := J μ b) (P := fun r => Spoilt r.2.1) (leaves_map' (leaves_served (answers_grows μ b x _) _ _) fun r => h r.1.2)
theorem J_step (x) (u u' : St (M := M) E) (g : Good E u u') : Tied (fun r r' => r.1 = r'.1 ∧ Good E r.2 r'.2) (Spoilt ·.2.1.1) (Spoilt ·.2.1.1)
    (under (G μ E) (J μ true) x u) (under (G μ E) (J μ false) x u') := by
  obtain ⟨⟨⟨log, C, U⟩, t, l⟩, s, T⟩ := u
  obtain ⟨⟨⟨log', C', U'⟩, t', l'⟩, s', T'⟩ := u'
  simp only [Good] at g
  obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, ns, tb⟩ := g
  have fr : ∀ e ∈ C, Fresh log e := fun e m => not_not.1 fun n => ns ⟨e, m, n⟩
  have inner {β : Type} {P : β → Prop} {p : S.Reads M.V β} (hp : Leaves P p) :=
    under_tied μ E (l := acts log) (fun e m => (fr e m).1) (fun e o f => f.1 o) hp (s := s) tb
  rcases x with x | (e | a | p) | e
  · simp only [under, nest, ah_inl, ah_ask, ah_test, mh_inl, mh_output, mh_act, mh_peek, serve_map, serve_call, lawWith_map, PMF.map_comp]
    exact (inner (Hop.leaves_true _)).map (fun r r' ⟨a, _, b, c⟩ => ⟨(congrArg Prod.fst a :), rfl, rfl, by simp [a], b, rfl, ns, c⟩)
      (fun _ => False.elim) fun _ => False.elim
  · by_cases m : e ∈ C
    · exact .bad (J_spoilt μ E fun s h => ⟨e, h.1 e m, h.2.2.2 e rfl⟩) (J_spoilt μ E fun s h => ⟨e, h.1 e m, h.2.2.2 e rfl⟩)
    have ns' (y) : ¬ Spoilt (⟨.output e, y⟩ :: log, C, U) := fun ⟨e', m', n⟩ => n (fresh_output.2 ⟨fr e' m', fun q => m (q ▸ m')⟩)
    simp only [under, nest, ah_inl, ah_ask, ah_test, mh_inl, mh_output, mh_act, mh_peek, serve_map, serve_call, lawWith_map, PMF.map_comp, lawWith_seq, PMF.map_bind]
    refine (inner (Hop.leaves_true _)).then' fun ⟨d, s₁, T₁⟩ ⟨d', s₁', T₁'⟩ ⟨a, _, b, c⟩ => ?_
    obtain rfl : d = d' := a
    obtain rfl : s₁ = s₁' := b
    dsimp only at c
    have c' (y) := c.mono (H' := (¬ Fresh (⟨.output e, y⟩ :: log) ·)) fun e' n f => n (fresh_output.1 f).1
    cases d
    · simp only [Bool.false_eq_true, if_false, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, ns' _, c' _⟩
    · simp only [if_true, lawWith_map, lawWith_call, priv_inr, PMF.map_comp]
      rw [← ((c.2 e).2 m).1]
      exact .same _ fun v => ⟨rfl, rfl, rfl, rfl, rfl, rfl, ns' _, (c' _).entry m (fun f => (fresh_output.1 f).2 rfl) _⟩
  · simp only [under, nest, ah_inl, ah_ask, ah_test, mh_inl, mh_output, mh_act, mh_peek, serve_map, serve_call, lawWith_map, PMF.map_comp, lawWith_seq, PMF.map_bind, lawWith_pure,
      PMF.pure_map]
    refine (inner (M.keeps a t)).then' fun ⟨b, s₁, T₁⟩ ⟨b', s₁', T₁'⟩ ⟨q, k, q', c⟩ => ?_
    obtain rfl : b = b' := q
    obtain rfl : s₁ = s₁' := q'
    by_cases o : ∃ e ∈ C, Opened ((a, b.1) :: acts log) e
    · obtain ⟨e, m, o⟩ := o
      refine .bad (fun r hr => ?_) fun r hr => ?_ <;>
      · obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨e, m, fun f => (fresh_act.1 f).2 ((lawWith_leaves (leaves_via k _) _ y hy).symm ▸ o)⟩
    · refine (under_tied μ E (H := fun e => ¬ Fresh log e ∨ Opened ((a, b.1) :: acts log) e) (fun e m n => o ⟨e, m, n⟩)
        (fun _ => .inr) k (c.mono fun _ => .inl)).then' fun ⟨r, s₂, T₂⟩ ⟨r', s₂', T₂'⟩ ⟨q, k, q', c⟩ => ?_
      obtain rfl : r = r' := q
      have k : S.done a r.1 = b.1 := k
      refine .pure ⟨rfl, rfl, rfl, rfl, q', by simp [note, k], fun ⟨e, m, n⟩ => n (fresh_act.2 ⟨fr e m, fun u => o ⟨e, m, k ▸ u⟩⟩),
        c.mono fun e h f => h.elim (· (fresh_act.1 f).1) fun u => (fresh_act.1 f).2 (k ▸ u)⟩
  · simp only [under, nest, ah_inl, ah_ask, ah_test, mh_inl, mh_output, mh_act, mh_peek, serve_map, serve_call, lawWith_map, PMF.map_comp]
    exact (inner (Hop.leaves_true _)).map (fun r r' ⟨a, _, b, c⟩ => ⟨a, rfl, rfl, rfl, b, rfl, ns, c⟩)
      (fun _ => False.elim) fun _ => False.elim
  · by_cases f : Fresh log e
    swap
    · exact .bad (J_spoilt μ E fun s h => ⟨e, h.2.2.1 e rfl, fun g => f (h.2.1 e g)⟩)
        (J_spoilt μ E fun s h => ⟨e, h.2.2.1 e rfl, fun g => f (h.2.1 e g)⟩)
    have ns' : ¬ Spoilt (log, insert e C, U) := fun ⟨e', m', n⟩ => n (m'.elim (· ▸ f) (fr e'))
    simp only [under, nest, ah_inl, ah_ask, ah_test, mh_inl, mh_output, mh_act, mh_peek, serve_seq, serve_call, lawWith_map, PMF.map_comp, lawWith_seq, PMF.map_bind, PMF.bind_bind]
    refine (inner (Hop.leaves_true _)).then' fun ⟨d, s₁, T₁⟩ ⟨d', s₁', T₁'⟩ ⟨a, _, b, c⟩ => ?_
    obtain rfl : d = d' := a
    obtain rfl : s₁ = s₁' := b
    dsimp only at c
    have c' := c.named (e := e) (not_not.2 f)
    cases d
    · simp only [Bool.false_eq_true, if_false, lawWith_pure, PMF.pure_bind, or_true, if_true, serve_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, ns', c'⟩
    · simp only [if_true, lawWith_map, lawWith_call, priv_inr, PMF.map_comp, PMF.bind_map, Function.comp_def, true_or, serve_pure,
        lawWith_pure, PMF.pure_map, Bool.false_eq_true, false_or, reduceCtorEq, if_false, serve_map]
      refine .right _ fun w => ?_
      have : ∀ o : Option S.Out, (o.elim (sample (μ e)) pure : Prog _ (Two R S.Reply) _).serve (mh μ M) (t, acts log) =
          (·, t, acts log) <$> o.elim (sample (μ e)) pure := fun o => by cases o <;> rfl
      erw [this, lawWith_map, lawWith_cell, PMF.map_comp, PMF.map_comp, c.at (not_not.2 f)]
      exact .same _ fun v => ⟨rfl, rfl, rfl, rfl, rfl, rfl, ns', c'.drawn (.inl rfl) _ _⟩
theorem ideal_eq (A : S.Tester) :
    E.Pr ((M.game μ).run ((S.answers μ true).run A) ()) = E.Pr ((M.game μ).run ((S.answers μ false).run A) ()) := by
  have e (b) : (M.game μ).run ((S.answers μ b).run A) () = aside (nu μ M) (M.under [] M.start >>= fun y =>
      (fun r => r.1 ∧ ∀ e ∈ r.2.1.2.1, Fresh r.2.1.1 e) <$> (A y.1).serve (J μ b) (([], ∅, fun _ => none), y.2, [])) := by
    exact congrArg (aside _) ((run_run _ (codeOf (M.game μ)) A ()).trans (bind_map_left _ _ _))
  rw [e, e, pr_aside, pr_aside]
  refine congrArg (fun f => (mean E.start f).toReal) (funext fun s => ?_)
  simp only [mean_lawWith_seq, mean_lawWith_map, mean_lawWith_serve]
  refine under_tied μ E (C := ∅) (U := fun _ => none) (H := (¬ Fresh [] ·)) (l := []) nofun (fun e o f => f.1 o) (Hop.leaves_true _)
    ⟨fun _ => rfl, fun _ => ⟨nofun, fun _ => ⟨rfl, rfl, fun h => absurd rfl h⟩⟩⟩ _ _
    (fun ⟨y, s, T⟩ ⟨y', s', T'⟩ ⟨a, _, b, c⟩ => ?_) (fun _ => False.elim) fun _ => False.elim
  obtain rfl : y = y' := a
  have st (b x) (u : St (M := M) E) (h : Spoilt u.1.1) := J_spoilt μ E (b := b) (x := x) (u := u) fun s g =>
    let ⟨e, m, n⟩ := h; ⟨e, g.1 e m, fun f => n (g.2.1 e f)⟩
  refine Tied.run (J_step μ E) (st true) (st false) (Hop.leaves_true (A y.1)) ⟨rfl, rfl, rfl, b, rfl, nofun, c⟩ _ _
    (fun r r' ⟨a, _, g⟩ => by rw [a, g.1, g.2.1]) (fun r ⟨e, m, n⟩ => ind_neg fun h => n (h.2 e m)) fun r ⟨e, m, n⟩ => ind_neg fun h => n (h.2 e m)
theorem delta_hides (A : S.Tester) : |S.pseudorandom E μ A| ≤
    M.delta E μ ((S.answers μ true).run A) + M.delta E μ ((S.answers μ false).run A) := by
  rw [pseudorandom, test_eq, test_eq, Sim.delta, Sim.delta, ← ideal_eq, abs_sub_comm (S.real E ((S.answers μ false).run A))]
  exact abs_sub_le _ _ _
theorem ah_calls (m : Q ⊕ S.Ask → Bool) (b x s) : Law.Calls m (ah μ b x s) (m (Laws.asked S x)).toNat := by
  rcases x with x | c | e
  · exact calls_map_call _ _ le_rfl
  · exact calls_map_call _ _ le_rfl
  · refine ⟨le_rfl, fun y => ?_⟩
    show Law.Calls m (ite _ _ _) _
    split
    · trivial
    · cases s.2.2 e
      exacts [fun _ _ => trivial, trivial]
theorem ah_lifted (b) {o : Q ⊕ S.Ask ⊕ S.Entry → Bool} {a : Q ⊕ S.Ask → Bool} (e : ∀ x, o x = a (Laws.asked S x))
    (m : ∀ x, o x → S.markTest x) (A) : Lifted (S.answers μ b) o a 0 A := by
  refine lifted_free (c := S.answers μ b) (fun x s h => ?_) (fun _ => trivial)
    (fun x s h => calls_mono (ah_calls μ a b x s) (by simpa [← e] using h)) (fun _ _ => trivial) A
  have := m x h
  rcases x with x | (_ | _ | p) | _
  exacts [⟨call (R := Two R S.Reply) (.inl x), plain_call ((e _).symm.trans h) le_rfl, rfl⟩, (nomatch this), (nomatch this),
    ⟨call (R := Two R S.Reply) (.inr (.peek p)), plain_call ((e _).symm.trans h) le_rfl, rfl⟩, (nomatch this)]
theorem deltaHides : Laws.DeltaHides := fun _ _ S μ => ⟨fun _ E A => delta_hides μ E A, fun b => ⟨fun E A => by rw [test_eq]; rfl,
  relays_of fun m _ => ⟨fun _ => trivial, ah_calls μ m b, fun _ _ => trivial⟩, fun A =>
  ⟨ah_lifted μ b (by rintro (_ | (_ | _ | _) | _) <;> rfl) (fun _ => id) A,
    ah_lifted μ b (by rintro (_ | _ | _) <;> rfl) (by rintro (_ | _) h; exacts [rfl, (nomatch h)]) A⟩⟩⟩
end Vrf.Core.Proof
