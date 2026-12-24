import WalkPrivacy.MachineDefs
import Ledger.PlanConstruction
/-! 𝓜 runs the halted game. -/
open Classical
noncomputable section
namespace WalkPrivacy
open Reproofs Law MaskedHiding Adv NodeHiding PrunedLedger
open PrunedLedger.Forge (AdvY forgesY toSign)
variable {U : ℕ} {P : Params} {S : Scheme ℕ} {E : Env U ℕ} {h : Hon U ℕ} {B B' : Box} {s : Bool} {m : Pair U}

theorem get_host (N : NoteName) : N.get P (host E) h = N.get P E h := by cases N <;> rfl
theorem pay_host (y : Payee U) : y.get (host E) = y.get E := by cases y <;> rfl
theorem ask_host (q : Ask U) : q.get P (host E) h = q.get P E h := by simp only [Ask.get, get_host, pay_host]
theorem prove_sig {H K p ch ℓ fee} (a b) :
    prove P H K p a ch ℓ fee = (prove P H K p b ch ℓ fee).map fun Y => {Y with sw := p.sw a} := by
  unfold PrunedLedger.prove
  simp only []
  split
  · rename_i c; rw [if_pos (by exact c)]; rfl
  · rename_i c; rw [if_neg (by exact c)]; rfl

theorem move_host (e : B'.v = B.v) : let r' := moveR P S (host E) h B' (m.move s); let r := moveR P S E h B (m.move s)
    r'.1 = r.1 ∧ r'.2.1 = r.2.1 ∧ r'.2.2.v = r.2.2.v := by
  cases m with
  | address x => exact ⟨rfl, rfl, e⟩
  | opn p i fee => simp only [Pair.move, moveR, Move.shows, get_host]; exact ⟨rfl, trivial, e⟩
  | list x f => simp only [Pair.move, moveR, Move.shows, get_host]; exact ⟨rfl, trivial, e⟩
  | credit x => simp only [Pair.move, moveR, get_host]; exact ⟨rfl, trivial, e⟩
  | plan x =>
    simp only [Pair.move, moveR, ask_host]
    by_cases c : (x s).2.2.Allowed h (x s).1 ∧ ((x s).2.1.get P E h).Ok P E.H (E.K (x s).1)
    · rw [if_pos c, if_pos (by exact c)]; exact ⟨rfl, by cases (x s).2.2 <;> rfl, e⟩
    · rw [if_neg c, if_neg (by exact c)]; exact ⟨rfl, rfl, e⟩
  | release p ch ℓ fee =>
    simp only [Pair.move, moveR]
    rcases h.plans[p]? with _ | y
    · exact ⟨rfl, rfl, e⟩
    simp only [Option.bind_some]
    by_cases c : RulesM P ch
    swap; · simp only [if_neg c]; exact ⟨trivial, trivial, e⟩
    simp only [if_pos c]
    rw [prove_sig _ (y.sig P S E)]
    show let o := prove P E.H (E.K y.a) (y.plan P E) (y.sig P S E) ch ℓ fee; _
    erw [show prove P (host E).H ((host E).K y.a) (y.plan P (host E)) (y.sig P S E) ch ℓ fee
      = prove P E.H (E.K y.a) (y.plan P E) (y.sig P S E) ch ℓ fee from rfl]
    rcases prove P E.H (E.K y.a) (y.plan P E) (y.sig P S E) ch ℓ fee with _ | Y
    · exact ⟨rfl, rfl, e⟩
    · exact ⟨rfl, rfl, congrArg (_ ++ ·) e⟩

theorem move_plans : let h' := (moveR P S E h B (m.move s)).2.1
    h'.plans = h.plans ∨ ∃ e : Entry U ℕ, h'.plans = h.plans ++ [e] ∧ e.q.Ok P E.H (E.K e.a) := by
  cases m with
  | plan x =>
    simp only [Pair.move, moveR]
    split
    · rename_i c; exact .inr ⟨_, rfl, c.2⟩
    · exact .inl rfl
  | release p ch ℓ fee => simp only [Pair.move, moveR]; split <;> exact .inl rfl
  | _ => exact .inl rfl

theorem form_plan {Y an} (e : (moveR P S E h B (m.move s)).1 = .form Y an) :
    ∃ p ch ℓ fee y, m = .release p ch ℓ fee ∧ h.plans[p]? = some y := by
  cases m with
  | release p ch ℓ fee =>
    rcases c : h.plans[p]? with _ | y
    · simp only [Pair.move, moveR, c] at e; cases e
    · exact ⟨_, _, _, _, y, rfl, c⟩
  | plan x => simp only [Pair.move, moveR] at e; split at e <;> cases e
  | _ => cases e

theorem after_rels (R : Rec U) (m r) : R.rels ⊆ (R.after m r).rels := by
  unfold Rec.after; split <;> first | exact fun _ a => a | exact fun _ => .tail _
theorem signed_mono {R R' : Rec U} {h' : Hon U ℕ} (a : R.rels ⊆ R'.rels) (b : h.plans <+: h'.plans) :
    signed P E h R ⊆ signed P E h' R' := fun x m => by
  obtain ⟨r, m', e⟩ := List.mem_filterMap.1 m
  obtain ⟨y, c, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨l, b⟩ := b
  exact List.mem_filterMap.2 ⟨r, a m', by
    rw [← b, List.getElem?_append_left (List.getElem?_eq_some_iff.1 c).1, c]; rfl⟩

variable {Q N : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Out : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) {g : Test U} {τ : Tau} {ξ : Ξ}
/-- what holds when the run ends at a form -/
def Fnd (P : Params) (S : Scheme ℕ) (g : Test U) (s : Bool) (τ : Tau) (E : Env U ℕ) (R : Rec U) (h : Hon U ℕ)
    (m : Pair U) (o : Bk) (Y : Form) : Prop :=
  Reach P S s E R h ∧ w.chk τ m o ∧ Y ∈ m.chains.flatten.flatten ∧ ∃ B cm, Counts P R B cm m ∧ g s (host E) h R cm Y

theorem mach_run (hP : P.Ok) (sk : Fin U → Fin N) (hs : ∀ a, E.sk a = sk a) (hk : ∀ a, (E.K a).avk = S.pub (sigKey E.H (sk a)))
    (v : End U Bk → Out) (a) (f) (A : AdvB U Bk _) : ∀ R h B B' n l log t, B'.v = B.v → Reach P S s E R h →
    (∀ e ∈ h.plans, e.q.Ok P E.H (E.K e.a)) → log ⊆ signed P (host E) h R →
    (∀ z ∈ t, ∃ e, h.plans[z.1]? = some e ∧ z.2 = e.sig P S E) →
    let D := w.mach P S g s τ ξ (host E) a A R h B' n t
    let e := D.run P S E.H (fun a => sk a) l
    (w.byte P S True g s v τ ξ E A R h B n).eval id a = v e.1 ∧ ∀ R h m o Y, e.1 = .found R h m o Y →
      Fnd w P S g s τ E R h m o Y ∧ (¬ NoForgery E.H S (signed P (host E) h R) (E.K (f e.1 e.2).1).avk (f e.1 e.2).2 →
        forgesY P E.H S sk (D.names f l) log [] = true) := by
  induction A with
  | out b => intros; exact ⟨rfl, nofun⟩
  | wit x y D k ih =>
    intro R h B B' n l log t e
    refine ih R h _ _ n l log t ?_
    show (B'.addV P E.H x y D).v = _
    unfold Box.addV; split
    exacts [congrArg (x :: ·) e, e]
  | move m o k ih =>
    intro R h B B' n l log t e r ok lg ht
    obtain ⟨m1, m2, m3⟩ := move_host (P := P) (S := S) (E := E) (h := h) (s := s) (m := m) e
    have ct : ∀ cm, Counts P R B' cm m = Counts P R B cm m := fun cm => by cases B; cases B'; cases e; rfl
    have fp := fun Y an => form_plan (P := P) (S := S) (E := E) (h := h) (B := B) (s := s) (m := m) (Y := Y) (an := an)
    have st := fun cm => Reach.step B cm m r
    have mp := move_plans (P := P) (S := S) (E := E) (h := h) (B := B) (s := s) (m := m)
    simp only [World.byte, World.mach, ct, m1, m2, true_and, show (host E).H = E.H from rfl]
    generalize (moveR P S (host E) h B' (m.move s)).2.2 = B2' at m3
    generalize moveR P S E h B (m.move s) = y at m3 fp st mp
    clear m1 m2
    generalize cmOf _ _ = cm
    obtain ⟨y, h', B2⟩ := y
    have pre : h.plans <+: h'.plans := mp.elim (fun c => c ▸ List.prefix_rfl) fun ⟨_, c, _⟩ => c ▸ List.prefix_append ..
    have ok' : ∀ e ∈ h'.plans, e.q.Ok P E.H (E.K e.a) := mp.elim (fun c => c ▸ ok) fun ⟨_, c, d⟩ =>
      c ▸ List.forall_mem_append.2 ⟨ok, List.forall_mem_singleton.2 d⟩
    have lg' : log ⊆ signed P (host E) h' (R.after m y) := fun _ c => signed_mono (after_rels R m y) pre (lg c)
    have up : ∀ {p : ℕ} {e}, h.plans[p]? = some e → h'.plans[p]? = some e := fun c => by
      obtain ⟨u, pre⟩ := pre
      rw [← pre, List.getElem?_append_left (List.getElem?_eq_some_iff.1 c).1, c]
    have ht' : ∀ z ∈ t, ∃ e, h'.plans[z.1]? = some e ∧ z.2 = e.sig P S E := fun z c => (ht z c).imp fun _ => .imp_left up
    by_cases c : w.chk τ m o ∧ Counts P R B cm m
    swap; · simp only [if_pos c]; exact ⟨rfl, nofun⟩
    simp only [if_neg (not_not.mpr c)]
    rcases fd : m.chains.flatten.flatten.find? fun Y => g s (host E) h R cm Y with _ | Y
    swap
    · refine ⟨rfl, fun _ _ _ _ _ q => ?_⟩
      cases q
      refine ⟨⟨r, c.1, List.mem_of_find?_eq_some fd, B, cm, c.2, by simpa using List.find?_some fd⟩, fun q => ?_⟩
      refine decide_eq_true ⟨List.not_mem_nil, fun u => q fun j a b d => ?_⟩
      rw [hk] at b d ⊢
      exact (u j a b d).imp fun _ z => ⟨lg z.1, z.2⟩
    rcases y with _ | _ | ⟨Y, an⟩
    · exact ih _ _ _ _ _ _ _ _ _ _ m3 (st cm c.2) ok' lg' ht'
    · exact ih _ _ _ _ _ _ _ _ _ _ m3 (st cm c.2) ok' lg' ht'
    by_cases hn : n < Q
    swap; · simp only [dif_neg hn]; exact ⟨rfl, nofun⟩
    obtain ⟨p, ch, ℓ, fee, y, rfl, hy⟩ := fp Y an rfl
    have ts : toSign P E.H (S.pub (sigKey E.H (sk y.a))) (y.plan P (host E)).run = some ((y.plan P E).run.msg E.H) :=
      if_pos ⟨hk _, plan_device hP (ok y (List.mem_of_getElem? hy))⟩
    have ht2 : ∀ z ∈ (p, y.sig P S E) :: t, ∃ e, h'.plans[z.1]? = some e ∧ z.2 = e.sig P S E :=
      List.forall_mem_cons.2 ⟨⟨y, up hy, rfl⟩, ht'⟩
    rcases lk : t.lookup p with _ | sg
    · simp only [dif_pos hn, getSig, lk, sigOf, hy, Option.elim_some, Option.map_some, Option.getD_some, Dev.run, Dev.names,
        forgesY, reply, ts, show S.sign (sigKey E.H (sk y.a)) ((y.plan P E).run.msg E.H) = y.sig P S E from hs y.a ▸ rfl]
      split
      · exact ⟨rfl, nofun⟩
      · exact ih _ _ _ _ _ _ _ _ _ _ m3 (st cm c.2) ok'
          (List.cons_subset.2 ⟨List.mem_filterMap.2 ⟨_, .head _, by rw [up hy]; rfl⟩, lg'⟩) ht2
    · obtain ⟨l₁, l₂, q, -⟩ := List.lookup_eq_some_iff.1 lk
      obtain ⟨y', hy', rfl⟩ : ∃ e, h.plans[p]? = some e ∧ sg = e.sig P S E := ht (p, sg) (by simp [q])
      cases hy.symm.trans hy'
      simp only [dif_pos hn, getSig, lk, sigOf, hy, Option.elim_some, Option.map_some, Option.getD_some]
      split
      · exact ⟨rfl, nofun⟩
      · exact ih _ _ _ _ _ _ _ _ _ _ m3 (st cm c.2) ok' lg' ht2
end WalkPrivacy
