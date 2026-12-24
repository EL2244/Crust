import Vrf.Transparency.Proof.Couple
import Vrf.Transparency.Statement.AllIdeal
/-! # The first round of steps, and the change of simulators before the second -/
noncomputable section
namespace Vrf.Transparency.Labelling
open Classical Common Vrf.Nizk Vrf.Core Function
variable {G X U Y Key Pub Z P K S α β τ : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop} (Γ : System rel V P K)

theorem game_map (a : Plan N) (lo : Low V S (Key × Key) P τ) (t : τ) (f : α → β) (F : Front R X U Y Key Pub V P S N α) :
    L.game Γ a lo t (f <$> F) = (fun r => (f r.1, r.2)) <$> L.game Γ a lo t F := serve_map ..
theorem queries_twin (p : Prog Z V α) (o : Γ.State) :
    Twin (fun r a => r.1 = a ∧ r.2.sim = o.sim) (p.serve (Γ.query true) o) (p.via (Γ.patched o.sim)) :=
  ((Twin.of_map_eq (g := id) ((Γ.queries_fst true p o).trans (id_map _).symm)).leaves (Γ.queries_kept true p o)
    (Hop.leaves_true _)).mono fun _ _ h => ⟨h.1, h.2.1.1⟩
theorem simStep_twin (σ : S) (o : Γ.State) : Twin (fun r a => r.1 = a.1 ∧ r.2.sim = a.2) (simStep Γ σ o) (Γ.simulate σ o.sim) :=
  ((Twin.of_map_eq (g := id) ((record_fst _ o.log).trans (id_map _).symm)).mono fun _ _ h => by cases h; exact ⟨rfl, rfl⟩).map_left
theorem plan_zero (j : Fin N) (l) : ¬ (plan false 0 False).ideal j l := by simp [plan, source]; split <;> simp
theorem plan_last (j : Fin N) (l) : (plan false N False).ideal j l ↔ l = true := by cases l <;> simp [plan, source]
theorem plan_two (t) (j : Fin N) (l) : (plan true t False).ideal j l ↔ l = true := by
  cases l <;> simp [plan, source]; split <;> simp
theorem plan_succ (t : ℕ) : plan (N := N) false t True = plan false (t + 1) False := by
  simp only [plan, Plan.mk.injEq]
  refine ⟨funext fun j => funext fun l => ?_, rfl, by simp, by simp⟩
  cases l <;> simp [source]
  split_ifs <;> simp <;> omega
/-- Two plans with the same ideal generations, from the same keys. -/
theorem pubOf_twin {a a' : Plan N} {j l} (e : a.ideal j l ↔ a'.ideal j l) {s s' : Held X Y Key Pub N}
    (h : s.keys = s'.keys ∧ s.fakes = s'.fakes ∧ s.tables = s'.tables) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2.keys = r'.2.keys ∧ r.2.fakes = r'.2.fakes ∧ r.2.tables = r'.2.tables)
      (L.pubOf a j l s) (L.pubOf a' j l s') := by
  simp only [pubOf, e, h.1, h.2.1]
  split <;> exact .maps _ fun _ => by simp [h]
theorem labelOf_twin {a a' : Plan N} {j l} (e : a.ideal j l ↔ a'.ideal j l) (x : X) {s s' : Held X Y Key Pub N}
    (h : s.keys = s'.keys ∧ s.fakes = s'.fakes ∧ s.tables = s'.tables) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2.keys = r'.2.keys ∧ r.2.fakes = r'.2.fakes ∧ r.2.tables = r'.2.tables)
      (L.labelOf (U := U) a j l x s) (L.labelOf a' j l x s') := by
  simp only [labelOf, e, h.1, h.2.1, h.2.2]
  split <;> exact .binds _ fun _ => .maps _ fun _ => by simp [h]

variable (h0 : ∀ z, Γ.set Γ.start z = none)
include h0
theorem real_twin (F : Front R X U Y Key Pub V P S N α) :
    Twin (fun a r => a = r.1) (L.real Γ F) (L.game Γ (plan false 0 False) (raw Γ False) () F) := by
  refine ((Twin.serve (Inv := fun s (u : Held X Y Key Pub N × Γ.σ × Unit) => s = u.1.keys ∧ u.2.1 = Γ.start) ?_ F
    (t := (Held.empty, Γ.start, ())) ⟨rfl, rfl⟩).mono fun _ _ h => h.1).map_left
  rintro c _ ⟨s, _, ⟨⟩⟩ ⟨rfl, rfl⟩
  rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;>
    simp only [realBack, uni, pubOf, labelOf, if_neg (plan_zero _ _), Γ.patched_unset h0, raw_serve, left_map, left_bind,
      Functor.map_map, _root_.map_bind, own_map, own_call, left_call, bind_pure_comp]
  · exact .maps _ fun _ => ⟨rfl, rfl, rfl⟩
  · exact .maps _ fun _ => ⟨rfl, rfl, rfl⟩
  · exact .maps _ fun _ => by simp
  · exact .binds _ fun _ => .maps _ fun _ => ⟨rfl, rfl, rfl⟩
  · exact .pure (by simp [keyOf, plan])
  · cases l <;> cases e : s.keys j <;> cases e' : s.keys j' <;>
      simp [plan, proveOf, raw_serve, Held.wit, e, e', Γ.patched_unset h0, via_self] <;> (try simp [raw]) <;>
      first | exact .pure ⟨rfl, rfl, rfl⟩ | exact .maps _ fun _ => ⟨rfl, rfl, rfl⟩
theorem allIdeal_twin (F : Front R X U Y Key Pub V P S N α) :
    Twin (fun a r => a = r.1) (L.allIdeal Γ F) (L.game Γ (plan false N False) (sim Γ False) (Γ.first, []) F) := by
  have c := Γ.ideal_blind_core false (F.serve (L.lateBack Γ) Held.empty)
  rw [System.ideal_false_blind] at c
  replace c := congrArg ((·.1.1) <$> ·) c
  simp only [Functor.map_map] at c
  rw [serve_serve_pair, Functor.map_map] at c
  rw [show L.allIdeal Γ F = _ from c]
  refine ((Twin.serve (Inv := fun (s : Held X Y Key Pub N × Γ.σ × List S × Prop)
    (u : Held X Y Key Pub N × Γ.σ × Γ.State × List (S × Key × Key)) => (s.1.keys = u.1.keys ∧ s.1.fakes = u.1.fakes ∧
      s.1.tables = u.1.tables) ∧ u.2.1 = Γ.start ∧ u.2.2.1.sim = s.2.1) ?_ F
      (s := (Held.empty, Γ.start, [], False)) (t := (Held.empty, Γ.start, Γ.first, [])) ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩).mono fun _ _ h => h.1).map_left
  rintro c ⟨s, _, i⟩ ⟨s', _, o, l'⟩ ⟨h, rfl, rfl⟩
  have pl {α} (p : World (Pubs R X U) V α) (i) : (System.plain p).serve Γ.coreHost i =
      (·, i) <$> p.via fun | .inl c => call (Sum.inl c) | .inr z => own (Γ.patched i.1 z) := by
    induction p using Prog.induction_do with
    | hp a => rfl
    | hs β l k ih => simp only [System.plain] at ih; simp [System.plain, ih]
    | hc x k ih => simp only [System.plain] at ih; cases x <;> simp [System.plain, ih, System.coreHost]
  have lf {α} (p : Prog (G ⊕ X) (Pubs R X U) α) (i : Γ.σ × List S × Prop) : (System.plain (left p)).serve Γ.coreHost i = (·, i) <$> left p := by
    rw [pl, left, via_via]; simp
  have ow {α} (p : Prog Z V α) (i : Γ.σ × List S × Prop) : (System.plain (own p : World (Pubs R X U) V α)).serve Γ.coreHost i =
      (·, i) <$> own (p.via (Γ.patched i.1)) := by
    rw [pl, own, own, via_via, via_via]; simp [own]
  simp only at h
  rcases c with ((c | z) | ⟨j, _ | _⟩ | ⟨j, _ | _, x⟩ | j | ⟨σ, j, j', _ | _⟩) <;>
    simp only [lateBack, uni, pubOf, labelOf, plan_last, Γ.patched_unset h0, left_map, left_bind, serve_map, serve_seq,
      Functor.map_map, _root_.map_bind, left_call, bind_pure_comp, lf, h.1, h.2.1, h.2.2, Bool.false_eq_true, if_true,
      if_false, bind_map_left, draw_serve, left_draw, serve_call, System.coreHost]
  · rw [pl]; simp only [via_call, Functor.map_map]; exact .maps _ fun _ => ⟨rfl, h, rfl, rfl⟩
  · rw [pl]; simp only [via_call, Functor.map_map, sim, own_map]
    have := (queries_twin Γ (call z) o).own (RG := Pubs R X U)
    rw [serve_call, via_call] at this
    exact (this.symm.mono fun _ _ e => ⟨e.1.symm, h, rfl, e.2⟩).map
  · exact .maps _ fun _ => by simp
  · exact .maps _ fun _ => by simp
  · exact .binds _ fun _ => .maps _ fun _ => ⟨rfl, h, rfl, rfl⟩
  · exact .binds _ fun _ => .maps _ fun _ => ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact .pure ⟨by simp [keyOf, plan], h, rfl, rfl⟩
  · cases e : s'.keys j <;> cases e' : s'.keys j' <;>
      simp [plan, proveOf, sim_serve, Held.wit, e, e', Γ.patched_unset h0, via_self, ow] <;>
      first | exact .pure ⟨rfl, h, rfl, rfl⟩ | exact ((queries_twin Γ _ o).own.symm.mono fun _ _ e => ⟨e.1.symm, h, rfl, e.2⟩).map
  · simp [plan, proveOf, sim]
    exact ((simStep_twin Γ σ o).own.symm.mono fun _ _ e => ⟨e.1.symm, h, rfl, e.2⟩).map
/-- The outer simulator of the first round becomes the inner one of the second, and the key of `t` is withheld. -/
theorem switch (t : Fin N) {F : Front R X U Y Key Pub V P S N Prop} (hF : Orderly L rel pubs sup (fun a m => t ∈ m.stolen → ¬ a) F)
    (W : Env _ (Hashes R X U V)) : W.Pr (Prod.fst <$> L.game Γ (plan false N False) (sim Γ False) (Γ.first, []) F) =
      W.Pr (Prod.fst <$> L.game Γ (plan true t False) (raw Γ False) () F) := by
  let Inv (m : Rec X U Y Pub N) (u : Held X Y Key Pub N × Γ.σ × Γ.State × List (S × Key × Key)) (u' : Held X Y Key Pub N × Γ.σ × Unit) :=
    (u.1.keys = u'.1.keys ∧ u.1.fakes = u'.1.fakes ∧ u.1.tables = u'.1.tables) ∧ u.2.1 = Γ.start ∧ u.2.2.1.sim = u'.2.1 ∧
      (m.Early → u'.2.1 = Γ.start)
  have step c m u u' (ok : Rec.ok L rel pubs sup c m) (i : Inv m u u') : Twin (fun r r' => r.1 = r'.1 ∧ Inv (Rec.next c m r.1) r.2 r'.2)
      (L.uni Γ (plan false N False) (sim Γ False) c u) (L.uni Γ (plan true t False) (raw Γ False) c u') ∨ c = .key t := by
    obtain ⟨s, _, o, l'⟩ := u
    obtain ⟨s', _, ⟨⟩⟩ := u'
    obtain ⟨h, rfl, rfl, ea⟩ := i
    rcases c with (((c | c) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;>
      simp only [uni, Γ.patched_unset h0, sim_serve, raw_serve, own_map, Functor.map_map]
    case key =>
      by_cases e : j = t
      · exact .inr (by rw [e])
      · exact .inl (.pure ⟨by simp [keyOf, plan, Fin.val_inj, e, show s.keys = s'.keys from h.1], h, rfl, rfl, ea⟩)
    all_goals refine .inl ?_
    · exact .maps _ fun _ => ⟨rfl, h, rfl, rfl, ea⟩
    · exact .maps _ fun _ => ⟨rfl, h, rfl, rfl, ea⟩
    · have := (queries_twin Γ (call z) o).own (RG := Pubs R X U)
      rw [via_call] at this
      exact (this.mono fun _ _ e => ⟨e.1, h, rfl, e.2, ea⟩).map
    · refine ((L.pubOf_twin ((plan_last j l).trans (plan_two t j l).symm) h).left.left.mono fun r _ e =>
        ⟨e.1, e.2, rfl, rfl, fun e => ea fun i l p g => e i l p ?_⟩).map
      exact (update_of_ne (by rintro rfl; cases g.symm.trans ok) ..).trans g
    · exact ((L.labelOf_twin ((plan_last j l).trans (plan_two t j l).symm) x h).left.mono fun r _ e => ⟨e.1, e.2, rfl, rfl, ea⟩).map
    · obtain ⟨l₀, p, p', g, g', ea', -⟩ := ok
      have w : s.wit j j' = s'.wit j j' := by simp only [Held.wit, show s.keys = s'.keys from h.1]
      cases l
      · have e : o.sim = Γ.start := ea (ea' rfl)
        have q p := (queries_twin Γ (α := Option P) p o).own (RG := Pubs R X U)
        simp only [e, Γ.patched_unset h0, via_self] at q
        by_cases n : j.val = t ∨ j'.val = t <;> cases e' : s'.wit j j' <;>
          simp [plan, proveOf, sim_serve, raw_serve, w, e, e', n, Γ.patched_unset h0, via_self] <;> try simp [raw]
        all_goals first | exact .pure ⟨rfl, h, rfl, e, fun _ => rfl⟩ | exact ((q _).mono fun _ _ e => ⟨e.1, h, rfl, e.2, fun _ => rfl⟩).map
      · simp [plan, proveOf, raw_serve, sim]
        exact ((simStep_twin Γ σ o).own.mono fun _ _ e => ⟨e.1, h, rfl, e.2, fun e => nomatch e _ _ _ g'⟩).map
  have stay (c : Back ((G ⊕ X) ⊕ Z) X S N) (m : Rec X U Y Pub N) (r : c.Reply (Hashes R X U V) Y Key Pub P) (h : t ∈ m.stolen) :
      t ∈ (Rec.next c m r).stolen := by
    rcases c with (((c | c) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp [Rec.next, h]
  have i0 : Inv Rec.empty (Held.empty, Γ.start, Γ.first, []) (Held.empty, Γ.start, ()) := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ => rfl⟩
  apply le_antisymm
  · refine (Order.Keeps.below (Inv := Inv) (Dead := fun m _ => t ∈ m.stolen) (fun c m u u' ok i => (step c m u u' ok i).imp_right ?_)
      (fun c m _ _ d => leaves_mono (Hop.leaves_true _) fun r _ => stay c m _ d) (fun _ _ _ _ _ _ => id) (fun _ _ _ h d => h d) hF i0).pr W
    rintro rfl; exact List.mem_cons_self
  · refine (Order.Keeps.below (Inv := fun m u u' => Inv m u' u) (Dead := fun m _ => t ∈ m.stolen)
      (fun c m u u' ok i => (step c m u' u ok i).imp (fun h => h.symm.mono fun _ _ e => ⟨e.1.symm, e.1 ▸ e.2⟩) ?_)
      (fun c m _ _ d => leaves_mono (Hop.leaves_true _) fun r _ => stay c m _ d) (fun _ _ _ _ _ _ => id) (fun _ _ _ h d => h d) hF i0).pr W
    rintro rfl; exact List.mem_cons_self
omit h0

variable (E : Env G R) (νX : X → PMF U) (ν : (z : Z) → PMF (V z)) {g np nv ns q n : ℕ} {ε : ℕ → ℕ → ℝ} {εs : ℝ}
  {read : K → Key × Key} (h1 : ¬ Γ.once) (law : Γ.Lawful g np nv ns) (hid : Γ.Hides ν ε) (hr : ∀ w, read (Γ.secret w) = w)
  (hs : ∀ x, ∀ u ∈ (νX x).support, sup x u) (stray : L.Stray εs) {F : Front R X U Y Key Pub V P S N Prop}
theorem test_le (a : Plan N) (M : Finset (Fin N)) (hM : ∀ j l, a.mark j l → j ∈ M ∧ a.ideal j l) (W : Env _ (Hashes R X U V))
    (stray : L.Stray εs) : W.Pr ((fun r => L.test Γ read pubs r.2) <$> L.game Γ a (sim Γ False) (Γ.first, []) F) ≤ M.card * εs :=
  (W.pr_mono_map _ fun _ _ ⟨_, _, p, _, m, o⟩ => ⟨p, m, o.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩).trans (L.game_stray Γ a _ stray M hM W F _)
include h1 law hid hr hs stray
/-- **The first round**, for any front that keeps to the order. -/
theorem first_round {Post} (hF : Orderly L rel pubs sup Post F) (fit : F.Fits q n) :
    |(world E νX ν).Pr (L.real Γ F) - (world E νX ν).Pr (L.allIdeal Γ F)| ≤ ε (q + n * max np ns) n + N * εs +
      ∑ test, ∑ t : Fin N, |L.fresh (world E νX ν) t (L.teller Γ read pubs false test t F)| := by
  set W := world E νX ν
  let H (test : Bool) (t : ℕ) := W.Pr ((fun r => if test then L.test Γ read pubs r.2 else r.1) <$>
    L.game Γ (plan false t False) (sim Γ False) (Γ.first, []) F)
  have chain test : |H test 0 - H test N| ≤ ∑ t : Fin N, |L.fresh W t (L.teller Γ read pubs false test t F)| := by
    simp only [fresh_eq, L.teller_real Γ _ _ _ _ hF, L.teller_ideal Γ _ _ _ _ hF, plan_succ]
    rw [Fin.sum_univ_eq_sum_range fun t => |H test t - H test (t + 1)|]
    simpa [Real.dist_eq] using dist_le_range_sum_dist (H test) N
  have a := Twin.pr_eq (A := id) (B := Prod.fst) ((L.real_twin Γ law.start F).mono fun _ _ e => iff_of_eq e) W
  have b := Twin.pr_eq (A := id) (B := Prod.fst) ((L.allIdeal_twin Γ law.start F).mono fun _ _ e => iff_of_eq e) W
  have c := L.game_hides Γ (plan false 0 False) E νX ν h1 law hid hr hs (fun _ _ _ _ _ _ => ⟨plan_zero _ _, plan_zero _ _⟩)
    (fun j j' l l₀ w _ => .inr (by cases l <;> simp_all [plan])) hF fit
  have d := L.test_le Γ (read := read) (pubs := pubs) (F := F) (plan false N False) Finset.univ
    (fun j l m => ⟨by simp, (plan_last j l).2 (by simpa [plan] using m)⟩) W stray
  have e := chain false
  have f := chain true
  simp only [H, id_map, if_true, Bool.false_eq_true, if_false, Finset.card_univ, Fintype.card_fin] at a b d e f
  rw [a, b, Fintype.sum_bool]
  rw [abs_le] at c e f ⊢
  constructor <;> linarith [c.1, c.2, e.1, e.2, f.1, f.2]
/-- One step of the second round. -/
theorem second_round (t : Fin N) (hF : Orderly L rel pubs sup (fun a m => t ∈ m.stolen → ¬ a) F) (fit : F.Fits q n) :
    |(world E νX ν).Pr (L.allIdeal Γ F) - (world E νX ν).Pr (Prod.fst <$> L.game Γ (plan true t True) (sim Γ False) (Γ.first, []) F)| ≤
      ε (q + n * max np ns) n + εs + ∑ test, |L.fresh (world E νX ν) t (L.teller Γ read pubs true test t F)| := by
  set W := world E νX ν
  have b := Twin.pr_eq (A := id) (B := Prod.fst) ((L.allIdeal_twin Γ law.start F).mono fun _ _ e => iff_of_eq e) W
  have late {j j' : Fin N} {l} (w : (plan true t False).who j j' l = .ask) : l = false ∧ (j.val = t ∨ j'.val = t) := by
    cases l <;> simp [plan] at w ⊢
    exact or_iff_not_imp_left.2 w
  have c := L.game_hides Γ (plan true t False) E νX ν h1 law hid hr hs
    (fun _ _ _ _ w e => by simp [plan_two, (late w).1, e (late w).1])
    (fun j j' l l₀ w e => by simpa [plan, (late w).1, e (late w).1] using (late w).2) hF fit
  have d := L.test_le Γ (read := read) (pubs := pubs) (F := F) (plan true t True) {t}
    (fun j l m => by
      obtain ⟨e, rfl⟩ : j = t ∧ l = false := by simpa [plan, Fin.val_inj] using m
      simp [plan, source, e]) W stray
  simp only [id_map, Finset.card_singleton, Nat.cast_one, one_mul] at b d
  rw [b, L.switch Γ law.start t hF, Fintype.sum_bool]
  simp only [fresh_eq, L.teller_real Γ _ _ _ _ hF, L.teller_ideal Γ _ _ _ _ hF, if_true, Bool.false_eq_true, if_false]
  rw [abs_le] at c
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [c.1, c.2, 
    le_abs_self (W.Pr (Prod.fst <$> L.game Γ (plan true t False) (sim Γ False) (Γ.first, []) F) -
      W.Pr (Prod.fst <$> L.game Γ (plan true t True) (sim Γ False) (Γ.first, []) F)),
    neg_abs_le (W.Pr (Prod.fst <$> L.game Γ (plan true t False) (sim Γ False) (Γ.first, []) F) -
      W.Pr (Prod.fst <$> L.game Γ (plan true t True) (sim Γ False) (Γ.first, []) F)),
    le_abs_self (W.Pr ((fun r => L.test Γ read pubs r.2) <$> L.game Γ (plan true t False) (sim Γ False) (Γ.first, []) F) -
      W.Pr ((fun r => L.test Γ read pubs r.2) <$> L.game Γ (plan true t True) (sim Γ False) (Γ.first, []) F))]
end Vrf.Transparency.Labelling
