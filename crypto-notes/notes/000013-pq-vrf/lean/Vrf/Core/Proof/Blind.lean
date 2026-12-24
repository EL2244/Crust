import Vrf.Core.Proof.Logs
import Vrf.Core.Proof.Lifts
/-! # A blind simulator gives anonymity and δ -/
noncomputable section
namespace Vrf.Core.Proof
namespace Blind
open Classical Common Vrf.Core.System
open scoped ENNReal
variable {Q β : Type} {R : Q → Type} {S : Ring Q R} {n : ℕ} (M : S.Blind n) (μ : PMF S.Out)

abbrev W := Two M.V fun _ : Fin n × S.In => S.Out
abbrev Below := Prog (Q ⊕ M.Z ⊕ Fin n × S.In) (Two R (W M))
def up (p : Prog (Q ⊕ M.Z) (Two R M.V) β) : Below M β := p.via fun
  | .inl x => call (R := Two R (W M)) (.inl x) | .inr z => call (R := Two R (W M)) (.inr (.inl z))
def nu : (z : M.Z ⊕ Fin n × S.In) → PMF (W M z) := (M.game μ).ν
def bh : (x : Q ⊕ (S.system n false).Ask) → (Fin n → S.PK) × M.τ → Below M (Two R (S.system n false).Reply x × (Fin n → S.PK) × M.τ) :=
  (M.game μ).host
theorem bh_inl (x s) : bh M μ (.inl x) s = (fun r => (r.1, s.1, r.2)) <$> up M (M.oracle x s.2) := rfl
theorem bh_output (e s) : bh M μ (.inr (.output e)) s = (fun y => (some y, s)) <$> call (R := Two R (W M)) (.inr (.inr e)) := rfl
theorem bh_prove (i l x m a s) : bh M μ (.inr (.act (.prove i l x m a))) s = if s.1 i ∈ l then
    call (R := Two R (W M)) (.inr (.inr (i, x))) >>= fun y => up M (M.prove l x m a y s.2) >>= fun r =>
      pure (some (some r.1.1, r.1.2), s.1, r.2) else pure (none, s) := rfl
theorem game_run (A) : (M.game μ).run A () = aside (nu M μ) (up M M.start >>= fun y => Prod.fst <$> (A y.1).serve (bh M μ) y) :=
  congrArg (aside _) (bind_map_left _ _ _)

/-! ## The simulator -/
theorem under_left (y l) (p : Prog (Q ⊕ M.Z) (Two R M.V) β) : (M.sim y).under l (left p) = up M p := by
  exact (via_via _ _ _).trans (congrArg (Prog.via · p) (funext fun x => by cases x <;> rfl))
def smh (y : S.Out) : (x : Q ⊕ (S.system n false).Ask) → ((Fin n → S.PK) × M.τ) × List (S.Act n × Bool) →
    Below M (Two R (S.system n false).Reply x × ((Fin n → S.PK) × M.τ) × List (S.Act n × Bool)) := ((M.sim y).game fun _ => μ).host
theorem smh_inl (y x s) : smh M μ y (.inl x) s = (fun r => (r.1, r.2, s.2)) <$> bh M μ (.inl x) s.1 :=
  congrArg (Functor.map _) ((via_map _ _ _).trans (congrArg _ (under_left M y s.2 _)))
theorem sim_host (y x s) : (fun r => (r.1, r.2.1)) <$> smh M μ y x s = bh M μ x s.1 := by
  have um {β γ : Type} (l) (f : β → γ) (p : Prog (Q ⊕ M.Z) (Two R M.V) β) : (M.sim y).under l (f <$> left p) = f <$> up M p :=
    (via_map _ _ _).trans (congrArg _ (under_left M y l p))
  rcases x with x | e | (⟨i, l, x, m, a⟩ | i) | p
  · rw [smh_inl, Functor.map_map]; exact id_map _
  · rfl
  · erw [bh_prove]
    by_cases h : s.1.1 i ∈ l
    · rw [if_pos h]
      show _ <$> ((M.sim y).under ((_, decide _) :: s.2) ((M.sim y).act _ (decide _) s.1) >>= _) = _
      simp only [h, decide_true]
      have o : Opened (S := S.system n false) ((.prove i l x m a, true) :: s.2) (i, x) := ⟨_, List.suffix_rfl, .inr ⟨l, m, a, .head _⟩⟩
      show _ <$> (((if Opened (S := S.system n false) _ (i, x) then _ else _) >>= fun v => (M.sim y).under _ (_ <$> left _)) >>= _) = _
      rw [if_pos o]
      refine congrArg (Prog.ask _) (funext fun v => ?_)
      show _ <$> ((M.sim y).under _ (_ <$> left _) >>= _) = up M _ >>= _
      erw [um]
      exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl)
    · rw [if_neg h]
      show _ <$> ((M.sim y).under ((_, decide _) :: s.2) ((M.sim y).act _ (decide _) s.1) >>= _) = _
      simp only [h, decide_false]; rfl
  · rfl
  · exact p.elim
theorem sim_run (y A) : ((M.sim y).game fun _ => μ).run A () = (M.game μ).run A () := by
  rw [game_run]
  refine congrArg₂ aside (funext fun z => by cases z <;> rfl) ?_
  show (_ <$> (M.sim y).under [] (_ <$> left _)) >>= _ = _
  erw [Sim.under, via_map, ← Sim.under, under_left, bind_map_left, bind_map_left]
  refine bind_congr fun r => ?_
  exact .trans (by
    exact (Law.bind_assoc (Prog.serve (smh M μ y) (A r.1) (r, [])) (fun r => .ret (r.1, r.2.1)) fun r => .ret r.1).symm) (congrArg (Functor.map Prod.fst) (serve_abs Prod.fst (sim_host M μ y) (A r.1) (r, [])))
theorem sim_still (y k) (h : M.Still μ k) : (M.sim y).Still (fun _ => μ) k := by
  rintro (x | _ | _ | p) s hx
  · obtain ⟨f, pl, e⟩ := h (.inl x) s.1 rfl
    refine ⟨f, pl, ?_⟩
    exact (smh_inl M μ y x s).trans ((congrArg _ e).trans (Functor.map_map ..))
  exacts [(nomatch hx), (nomatch hx), p.elim]

/-! ## Anonymity -/
abbrev Pairs (S : Ring Q R) (n : ℕ) := List ((Fin n × Fin n) × S.In)
def Tabs (P : Pairs S n) (T T' : Tab (W M)) : Prop := (∀ z, T (.inl z) = T' (.inl z)) ∧
  (∀ p ∈ P, T (.inr (p.1.2, p.2)) = T' (.inr (p.1.1, p.2))) ∧ (∀ e, (∀ p ∈ P, (p.1.2, p.2) ≠ e) → T (.inr e) = none) ∧
  ∀ e, (∀ p ∈ P, (p.1.1, p.2) ≠ e) → T' (.inr e) = none
variable {M}
theorem Tabs.side {P T T'} (t : Tabs M P T T') (z v) :
    Tabs M P (@Function.update _ _ (dec _) T (.inl z) v) (@Function.update _ _ (dec _) T' (.inl z) v) := by
  refine ⟨fun y => ?_, by simpa only [up_ne Sum.inr_ne_inl] using t.2⟩
  by_cases h : y = z
  · subst h; simp only [up_self]
  · simpa only [up_ne (Sum.inl_injective.ne h)] using t.1 y
theorem matched_iff {P : Pairs S n} (m : S.Matched n P) {p p'} (h : p ∈ P) (h' : p' ∈ P) :
    (p.1.2, p.2) = (p'.1.2, p'.2) ↔ (p.1.1, p.2) = (p'.1.1, p'.2) := by
  simp only [Prod.mk.injEq]
  exact ⟨fun e => ⟨(m p h p' h' e.2).2 e.1, e.2⟩, fun e => ⟨(m p h p' h' e.2).1 e.1, e.2⟩⟩
theorem Tabs.at {P T T'} (t : Tabs M P T T') {p} (m : S.Matched n (p :: P)) : T (.inr (p.1.2, p.2)) = T' (.inr (p.1.1, p.2)) := by
  by_cases h : ∃ p' ∈ P, (p'.1.2, p'.2) = (p.1.2, p.2)
  · obtain ⟨p', h, e⟩ := h
    rw [← e, ← (matched_iff m (.tail _ h) (.head _)).1 e]; exact t.2.1 p' h
  · rw [t.2.2.1 _ fun p' h' e => h ⟨p', h', e⟩, t.2.2.2 _ fun p' h' e => h ⟨p', h', (matched_iff m (.tail _ h') (.head _)).2 e⟩]
theorem Tabs.add {P T T'} (t : Tabs M P T T') {p} (m : S.Matched n (p :: P)) (v) : Tabs M (p :: P)
    (@Function.update _ _ (dec _) T (.inr (p.1.2, p.2)) v) (@Function.update _ _ (dec _) T' (.inr (p.1.1, p.2)) v) := by
  refine ⟨fun z => by simpa only [up_ne Sum.inl_ne_inr] using t.1 z, fun p' h => ?_, fun e h => ?_, fun e h => ?_⟩
  · by_cases e : (p'.1.2, p'.2) = (p.1.2, p.2)
    · rw [e, (matched_iff m h (.head _)).1 e]; simp only [up_self]
    · rw [up_ne (Sum.inr_injective.ne e), up_ne (Sum.inr_injective.ne (mt (matched_iff m h (.head _)).2 e))]
      exact t.2.1 p' ((List.mem_cons.1 h).resolve_left fun q => e (q ▸ rfl))
  · rw [up_ne (Sum.inr_injective.ne (h p (.head _)).symm)]; exact t.2.2.1 e fun p' h' => h p' (.tail _ h')
  · rw [up_ne (Sum.inr_injective.ne (h p (.head _)).symm)]; exact t.2.2.2 e fun p' h' => h p' (.tail _ h')
variable (E : Env Q R)
abbrev G := priv E (nu M μ)
theorem up_tied {P} (p : Prog (Q ⊕ M.Z) (Two R M.V) β) {s T T'} (t : Tabs M P T T') :
    Tied (fun r r' => r.1 = r'.1 ∧ True ∧ r.2.1 = r'.2.1 ∧ Tabs M P r.2.2 r'.2.2) (fun _ => False) (fun _ => False)
      (lawWith (G μ E) (up M p) (s, T)) (lawWith (G μ E) (up M p) (s, T')) := by
  rw [up, lawWith_via, lawWith_via]
  refine Tied.run (Rel := fun u u' : E.σ × Tab _ => u.1 = u'.1 ∧ Tabs M P u.2 u'.2) (B := fun _ => False) (B' := fun _ => False)
    (fun x u u' r => ?_) (fun _ _ => False.elim) (fun _ _ => False.elim) (Hop.leaves_true p) ⟨rfl, t⟩
  obtain ⟨s, T⟩ := u; obtain ⟨s', T'⟩ := u'; dsimp only at r; obtain ⟨rfl, t⟩ := r
  rcases x with x | z
  · simp only [lawWith_call, priv_inl]; exact .same _ fun _ => ⟨rfl, rfl, t⟩
  · simp only [lawWith_call, priv_inr]; rw [← t.1 z]; exact .same _ fun v => ⟨rfl, rfl, t.side z _⟩
theorem prove_tied {P} {i : Fin n × Fin n} {l x m a pk τ s T T'} (t : Tabs M P T T') (mt : S.Matched n ((i, x) :: P)) (h : pk i.2 ∈ l)
    (h' : pk i.1 ∈ l) : Tied (fun r r' => r.1 = r'.1 ∧ r.1.2.1 = pk ∧ r.2.1 = r'.2.1 ∧ Tabs M ((i, x) :: P) r.2.2 r'.2.2)
      (fun _ => False) (fun _ => False) (lawWith (G μ E) (bh M μ (.inr (.act (.prove i.2 l x m a))) (pk, τ)) (s, T))
      (lawWith (G μ E) (bh M μ (.inr (.act (.prove i.1 l x m a))) (pk, τ)) (s, T')) := by
  erw [bh_prove, bh_prove]
  simp only [if_pos h, if_pos h', lawWith_seq, lawWith_call, priv_inr, PMF.bind_map, lawWith_pure]
  erw [← t.at mt]
  exact .draw _ fun v => (up_tied μ E _ (t.add mt _)).then' fun r r' ⟨a, _, b, c⟩ => .pure ⟨by rw [a], rfl, b, c⟩

def sh (b : Bool) : (x : Q ⊕ (S.system n false).Ask ⊕ S.Either n) → (Fin n → S.PK) × Pairs S n →
    Prog _ (Two R (S.system n false).Reply) (S.Sides n x × (Fin n → S.PK) × Pairs S n) := (S.side n b).host
def grow : (Q ⊕ (S.system n false).Ask ⊕ S.Either n) → (Fin n → S.PK) × Pairs S n → Pairs S n
  | .inr (.inl (.output e)), s => ((e.1, e.1), e.2) :: s.2
  | .inr (.inl (.act (.prove i l x ..))), s => if s.1 i ∈ l then ((i, i), x) :: s.2 else s.2
  | .inr (.inr (i, l, x, _)), s => if s.1 i.1 ∈ l ∧ s.1 i.2 ∈ l then (i, x) :: s.2 else s.2
  | _, s => s.2
theorem sh_either (b i l x m a s) : sh (S := S) (n := n) b (.inr (.inr (i, l, x, m, a))) s = if s.1 i.1 ∈ l ∧ s.1 i.2 ∈ l then
    (·, s.1, (i, x) :: s.2) <$> call (R := Two R (S.system n false).Reply) (.inr (.act (.prove (if b then i.2 else i.1) l x m a)))
    else pure (none, s) := rfl
theorem sh_grow (b x s) : Leaves (·.2.2 = grow x s) (sh (S := S) (n := n) b x s) := by
  rcases x with x | (e | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩
  exacts [fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, p.elim, by
    rw [sh_either, grow]; split; exacts [fun _ => rfl, rfl]]
theorem grow_matched {x} {s : (Fin n → S.PK) × Pairs S n} (h : S.Matched n (grow x s)) : S.Matched n s.2 := by
  have t {p} (h : S.Matched n (p :: s.2)) : S.Matched n s.2 := fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)
  rcases x with x | (e | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩ <;> simp only [grow] at h
  exacts [h, t h, by split at h; exacts [t h, h], h, h, by split at h; exacts [t h, h]]
abbrev St := (((Fin n → S.PK) × Pairs S n) × (Fin n → S.PK) × M.τ) × E.σ × Tab (W M)
def Good (u u' : St (M := M) E) : Prop := u.1 = u'.1 ∧ u.2.1 = u'.2.1 ∧ u.1.1.1 = u.1.2.1 ∧ Tabs M u.1.1.2 u.2.2 u'.2.2
abbrev J (b : Bool) := nest (sh b) (bh M μ)
theorem J_grow {b x} {u : St (M := M) E} (h : ¬ S.Matched n (grow x u.1.1)) :
    ∀ r ∈ (under (G μ E) (J μ b) x u).support, ¬ S.Matched n r.2.1.1.2 :=
  under_leaves (k := J μ b) (P := fun r => ¬ S.Matched n r.2.1.2) (leaves_map' (leaves_served (sh_grow b x _) _ _) fun _ e => e ▸ h)
theorem J_step (x) (u u' : St (M := M) E) (g : Good E u u') : Tied (fun r r' => r.1 = r'.1 ∧ Good E r.2 r'.2)
    (¬ S.Matched n ·.2.1.1.2) (¬ S.Matched n ·.2.1.1.2) (under (G μ E) (J μ true) x u) (under (G μ E) (J μ false) x u') := by
  obtain ⟨⟨⟨pk, P⟩, pk', t⟩, s, T⟩ := u
  obtain ⟨_, s', T'⟩ := u'
  simp only [Good] at g
  obtain ⟨rfl, rfl, rfl, tb⟩ := g
  by_cases mt : S.Matched n (grow x (pk, P))
  swap
  · exact .bad (J_grow μ E mt) (J_grow μ E mt)
  rcases x with x | (e | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩
  · simp only [under, nest, sh, Ring.side, serve_map, serve_call, bh_inl, lawWith_map, PMF.map_comp]
    exact (up_tied μ E _ tb).map (fun r r' ⟨a, _, b, c⟩ => ⟨(congrArg Prod.fst a :), by simp [a], b, rfl, c⟩)
      (fun _ => False.elim) fun _ => False.elim
  · simp only [under, nest, sh, Ring.side, serve_map, serve_call, lawWith_map, PMF.map_comp]
    erw [bh_output]
    simp only [lawWith_map, lawWith_call, priv_inr, PMF.map_comp]
    erw [← tb.at mt]
    exact .same _ fun v => ⟨rfl, rfl, rfl, rfl, tb.add mt _⟩
  · simp only [under, nest, sh, Ring.side, serve_map, serve_call, lawWith_map, PMF.map_comp]
    by_cases h : pk i ∈ l
    · simp only [grow, if_pos h] at mt ⊢
      exact (prove_tied μ E (i := (i, i)) tb mt h h).map (fun r r' ⟨a, k, b, c⟩ => ⟨(congrArg Prod.fst a :), by simp [a], b, k.symm, c⟩)
        (fun _ => False.elim) fun _ => False.elim
    · erw [bh_prove]
      simp only [if_neg h, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, tb⟩
  · show Tied _ _ _ ((PMF.pure _).map _) ((PMF.pure _).map _)
    erw [PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, tb⟩
  · exact p.elim
  · simp only [under, nest, sh_either]
    by_cases h : pk i.1 ∈ l ∧ pk i.2 ∈ l
    · simp only [grow, if_pos h, serve_map, serve_call, lawWith_map, PMF.map_comp, if_true, Bool.false_eq_true, if_false] at mt ⊢
      exact (prove_tied μ E tb mt h.2 h.1).map (fun r r' ⟨a, k, b, c⟩ => ⟨(congrArg Prod.fst a :), by simp [a], b, k.symm, c⟩)
        (fun _ => False.elim) fun _ => False.elim
    · simp only [if_neg h, serve_pure, map_pure, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, tb⟩
theorem ideal_eq (A) : E.Pr ((M.game μ).run ((S.side n true).run A) ()) = E.Pr ((M.game μ).run ((S.side n false).run A) ()) := by
  have e (b) : (M.game μ).run ((S.side n b).run A) () = aside (nu M μ) (up M M.start >>= fun y =>
      (fun r => r.1 ∧ S.Matched n r.2.1.2) <$> (A y.1).serve (J μ b) ((y.1, []), y)) :=
    congrArg (aside _) ((run_run _ (codeOf (M.game μ)) A ()).trans (bind_map_left _ _ _))
  rw [e, e, pr_aside, pr_aside]
  refine congrArg (fun f => (mean E.start f).toReal) (funext fun s => ?_)
  simp only [mean_lawWith_seq, mean_lawWith_map, mean_lawWith_serve]
  refine up_tied μ E (P := []) _ ⟨fun _ => rfl, nofun, fun _ _ => rfl, fun _ _ => rfl⟩ _ _
    (fun ⟨y, s, T⟩ ⟨y', s', T'⟩ ⟨a, _, b, c⟩ => ?_) (fun _ => False.elim) fun _ => False.elim
  obtain rfl : y = y' := a
  have st (b x) (u : St (M := M) E) (h : ¬ S.Matched n u.1.1.2) := J_grow μ E (b := b) (x := x) (u := u) (mt grow_matched h)
  exact Tied.run (J_step μ E) (st true) (st false) (Hop.leaves_true (A y.1)) ⟨rfl, b, rfl, c⟩ _ _
    (fun r r' ⟨a, _, g⟩ => by rw [a, g.1]) (fun r h => ind_neg fun v => h v.2) fun r h => ind_neg fun v => h v.2
theorem sh_calls (b) {m : Q ⊕ (S.system n false).Ask → Bool} {k} (x s) (h : ∀ y, x = .inl y → (m (.inl y)).toNat ≤ k)
    (h' : ¬ x.isLeft → ∀ c, (m (.inr c)).toNat ≤ k) : Law.Calls m (sh b x s) k := by
  rcases x with x | (e | (⟨i, l, x, m, a⟩ | i) | p) | ⟨i, l, x, m, a⟩
  exacts [calls_map_call _ _ (h _ rfl), calls_map_call _ _ (h' nofun _), calls_map_call _ _ (h' nofun _), calls_map_call _ _ (h' nofun _),
    p.elim, Hop.calls_ite (calls_map_call _ _ (h' nofun _)) trivial]
end Blind
open Blind in
theorem blindHides : Laws.BlindHides := fun Q R S n => by
  refine ⟨fun M μ E => ⟨fun A => ?_, fun y => ⟨fun A => by rw [System.Sim.delta, sim_run]; rfl, sim_still M μ y⟩⟩, fun b => ⟨fun A => ?_, fun A N h j => ?_⟩⟩
  · rw [Ring.anonymous, Ring.Blind.delta, Ring.Blind.delta, ← ideal_eq, abs_sub_comm ((S.system n false).real E ((S.side n false).run A))]
    exact abs_sub_le _ _ _
  · refine lifted_free (c := S.side n b) (fun x s h => ?_) (fun _ => trivial)
      (fun x s h => sh_calls b x s (fun y e => absurd (e ▸ rfl) h) fun _ _ => le_rfl) (fun _ _ => trivial) A
    rcases x with x | _
    exacts [⟨Common.call (R := Common.Two R (S.system n false).Reply) (.inl x), plain_call rfl le_rfl, rfl⟩, (nomatch h)]
  · simpa using calls_run (c := S.side n b) (n₁ := 0) (n₃ := 0) (fun _ => trivial) (fun x s => sh_calls b x s (fun _ _ => Nat.zero_le _)
      fun h _ => by cases x; exacts [absurd rfl h, le_rfl]) (fun _ _ => trivial) h j
end Vrf.Core.Proof
