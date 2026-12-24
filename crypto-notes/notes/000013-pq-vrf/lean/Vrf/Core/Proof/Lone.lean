import Vrf.Core.Proof.Logs
import Vrf.Core.Proof.Lifts
/-! # Corruption of the only user -/
noncomputable section
namespace Vrf.Core.Proof
namespace Lone
open Classical Common Vrf.Core.System Vrf.Core.Scheme
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type} {S : Scheme Q R} (U : S.Users)

abbrev T (c : Bool) := S.system { U with corrupt := c }
def Asked (l : (T U false).Log) : Prop := ∃ i r, ⟨.act (.corrupt i), r⟩ ∈ l
def Taken (l : (T U true).Log) : Prop := ∃ i, (.corrupt i, true) ∈ acts l
def first : Prog Q R ((Fin U.n → S.PK) × (Fin U.n → S.SK × S.SK)) := (S.system U).start
variable {U}
theorem game_run (c) (win : (T U c).Goal α) (A) : ((T U c).game win).run A () =
    first U >>= fun y => (A y.1).serve (T U c).host (y.1, y.2, []) >>= fun r => win r.1 r.2 := bind_map_left _ _ _
theorem not_fresh (n : U.n = 1) (th : ∀ X, U.theft X = .univ) {l} (h : Taken U l) (e) : ¬ Fresh (S := T U true) l e := fun f => by
  obtain ⟨i, m⟩ := h
  obtain ⟨l₁, l₂, q⟩ := List.append_of_mem m
  have : e.1 = i := Fin.ext (by have := e.1.2; have := i.2; dsimp only at *; omega)
  exact f.1 ⟨_, List.suffix_rfl, .inl ⟨l₂, this ▸ q ▸ List.suffix_append _ _, by simp [th]⟩⟩
theorem acts_eq (l) : acts (S := T U true) l = acts (S := T U false) l :=
  congrArg (List.filterMap · l) (funext fun c => by rcases c with ⟨_ | (_ | _) | _, _⟩ <;> rfl)
theorem fresh_eq : Fresh (S := T U true) = Fresh (S := T U false) := funext fun l => funext fun e => by
  unfold Fresh; rw [acts_eq]; rfl
theorem taken_note {l c r} (h : Taken U l) : Taken U ((T U true).note c r l) := by
  obtain ⟨i, m⟩ := h
  cases c
  exacts [⟨i, m⟩, ⟨i, .tail _ m⟩, ⟨i, m⟩]
theorem asked_note {l c r} (h : Asked U l) : Asked U ((T U false).note c r l) := by
  obtain ⟨i, z, m⟩ := h
  cases c
  exacts [⟨i, z, .tail _ m⟩, ⟨i, z, .tail _ m⟩, ⟨i, z, m⟩]
theorem calm_note {l c r} (h : ¬ Asked U l) (hc : ∀ i, c ≠ .act (.corrupt i)) : ¬ Asked U ((T U false).note c r l) := fun ⟨i, z, m⟩ => by
  cases c
  exacts [(List.mem_cons.1 m).elim (fun q => nomatch congrArg Sigma.fst q) fun m => h ⟨i, z, m⟩,
    (List.mem_cons.1 m).elim (fun q => hc i (congrArg Sigma.fst q).symm) fun m => h ⟨i, z, m⟩, h ⟨i, z, m⟩]
theorem taken_asked {l} (h : Taken U l) : Asked U l := by
  obtain ⟨i, m⟩ := h
  obtain ⟨⟨_ | a | _, r⟩, m, e⟩ := List.mem_filterMap.1 m
  exacts [(nomatch e), by obtain rfl : a = .corrupt i := congrArg Prod.fst (Option.some.inj e); exact ⟨i, r, m⟩, (nomatch e)]
theorem host_same (c) (hc : ∀ i, c ≠ .inr (.act (.corrupt i))) (s) : (T U true).host c s = (T U false).host c s := by
  rcases c with _ | _ | (_ | i) | p
  exacts [rfl, rfl, rfl, absurd rfl (hc i), rfl]
theorem host_keeps (b) {P : (T U b).Log → Prop} (x) (s : (T U b).State) (h : P s.2.2) (k : ∀ c r, x = .inr c → P ((T U b).note c r s.2.2)) :
    Leaves (P ·.2.2.2) ((T U b).host x s) := by
  rcases x with x | c
  · exact Hop.leaves_map _ fun _ => h
  · rw [← bind_pure ((T U b).host (.inr c) s)]
    exact Hop.leaves_bind (host_note c s) fun r e => (e.2 ▸ k c r.1 rfl :)
theorem leaves_anyOf (l : List α) {f : α → Prog Q R Prop} (h : ∀ a, Leaves Not (f a)) : Leaves Not (anyOf l f) := by
  induction l with
  | nil => exact id
  | cons a l ih => exact Hop.leaves_bind (h a) fun u hu => Hop.leaves_bind ih fun w hw => not_or.2 ⟨hu, hw⟩
theorem predicts_le (n : U.n = 1) (th : ∀ X, U.theft X = .univ) (E : Env Q R) (m A) :
    (T U true).chance E ((T U true).predicts m) A ≤ (T U false).chance E ((T U false).predicts m) A := by
  rw [chance, chance, game_run, game_run]
  simp only [Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun s _ => ?_)
  simp only [mean_lawWith_seq, mean_lawWith_map, mean_lawWith_serve]
  refine mean_mono _ fun y _ => ?_
  refine (Tied.run (h := under E.answer (T U true).host) (h' := under E.answer (T U false).host)
    (Rel := fun u u' => u = u' ∧ ¬ Asked U u'.1.2.2) (B := fun u => Taken U u.1.2.2) (B' := fun u => Asked U u.1.2.2) ?_
    (fun x u h => under_leaves (k := (T U true).host) (P := fun r => Taken U r.2.2.2) (host_keeps true x u.1 h fun _ _ _ => taken_note h))
    (fun x u h => under_leaves (k := (T U false).host) (P := fun r => Asked U r.2.2.2) (host_keeps false x u.1 h fun _ _ _ => asked_note h))
    (Hop.leaves_true (A y.1.1)) (s := ((y.1.1, y.1.2, []), y.2)) ⟨rfl, fun ⟨_, _, m⟩ => nomatch m⟩ _
    (fun r => if Asked U r.2.1.2.2 then 0 else mean (lawWith E.answer ((T U false).predicts m r.1 r.2.1) r.2.2) fun r => ind r.1)
    ?_ (fun r h => ?_) fun r h => if_pos h).le.trans (mean_mono _ fun r _ => ?_)
  · rintro x u _ ⟨rfl, h⟩
    by_cases hc : ∃ i, x = .inr (.act (.corrupt i))
    · obtain ⟨i, rfl⟩ := hc
      exact .bad (under_leaves (k := (T U true).host) (P := fun r => Taken U r.2.2.2) ⟨i, .head _⟩)
        (under_leaves (k := (T U false).host) (P := fun r => Asked U r.2.2.2) ⟨i, _, .head _⟩)
    · rw [under, host_same x fun i e => hc ⟨i, e⟩]
      exact .self _ fun r hr => ⟨rfl, rfl, under_leaves (k := (T U false).host) (P := fun r => ¬ Asked U r.2.2.2)
        (host_keeps false (P := (¬ Asked U ·)) x u.1 h fun _ _ e => calm_note h fun i q => hc ⟨i, q ▸ e⟩) r hr⟩
  · rintro ⟨a, u⟩ ⟨_, _⟩ ⟨rfl, -, rfl, h⟩
    rw [if_neg h]; simp only [predicts, fresh_eq]
  · exact (mean_ind_eq_zero _ _).2 (lawWith_leaves (leaves_anyOf _ fun g => Hop.leaves_map _ fun _ v => not_fresh n th h _ v.1) _)
  · split <;> simp

variable (μ : Fin U.n × S.In → PMF S.Out)
theorem tested_keeps (c b) {P : (T U c).Log → Prop} (x) (s : (T U c).State × (T U c).Drawn) (h : P s.1.2.2)
    (k : ∀ a r, x = .inr (.inl a) → P ((T U c).note a r s.1.2.2)) :
    Leaves (fun r => P r.2.1.2.2 ∧ r.2.2.1 = x.elim (fun _ => s.2.1) (·.elim (fun _ => s.2.1) (insert · s.2.1))) ((T U c).tested μ b x s) := by
  rcases x with x | a | e
  · exact Hop.leaves_map _ fun _ => ⟨h, rfl⟩
  · exact leaves_map' (host_keeps c (.inr a) s.1 h fun _ _ e => k _ _ (by cases e; rfl)) fun _ h => ⟨h, rfl⟩
  · refine Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_
    split
    exacts [⟨h, rfl⟩, Hop.leaves_map _ fun _ => ⟨h, rfl⟩]
def qh : (x : Q ⊕ (T U false).Ask ⊕ (T U false).Entry) → Prop → Prog _ (T U false).Tests ((T U false).Tests x × Prop) := (quits U).host
theorem nest_qh (b x u) : nest qh ((T U false).tested μ b) x u =
    (fun r => (r.1, u.1 ∨ ∃ i, x = .inr (.inl (.act (.corrupt i))), r.2)) <$> (T U false).tested μ b x u.2 := by
  rw [nest]; erw [serve_map, serve_call, Functor.map_map]
/-- The run of a tester, with a test `P` of the last log. -/
def val (E : Env Q R) (b : Bool) (P : (T U true).Log → Prop) (A : (T U true).Tester) : ℝ≥0∞ := mean E.start fun s =>
  mean (lawWith E.answer (first U) s) fun y =>
    mean (lawWith (under E.answer ((T U true).tested μ b)) (A y.1.1) (((y.1.1, y.1.2, []), ∅, fun _ => none), y.2)) fun r =>
      ind ((r.1 ∧ ∀ e ∈ r.2.1.2.1, Fresh r.2.1.1.2.2 e) ∧ P r.2.1.1.2.2)
theorem split (E : Env Q R) (b A) : E.Pr (((T U true).test μ b).run A ()) = (val μ E b (¬ Taken U ·) A).toReal + (val μ E b (Taken U) A).toReal := by
  have f (P) : val μ E b P A ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _
  rw [← ENNReal.toReal_add (f _) (f _), Env.pr_eq_mean]
  erw [show ((T U true).test μ b).run A () = first U >>= fun y => (A y.1).serve ((T U true).tested μ b) ((y.1, y.2, []), ∅, fun _ => none) >>=
    fun r => pure (r.1 ∧ ∀ e ∈ r.2.2.1, Fresh r.2.1.2.2 e) from bind_map_left _ _ _]
  simp only [mean_lawWith_seq, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_pure, val, ← mean_add]
  congr 2; funext s; congr 1; funext y; congr 1; funext r
  by_cases h : Taken U r.2.1.1.2.2 <;> simp [h]
theorem calm (E : Env Q R) (b A) : (val μ E b (¬ Taken U ·) A).toReal = E.Pr (((T U false).test μ b).run ((quits U).run A) ()) := by
  have e : ((T U false).test μ b).run ((quits U).run A) () = first U >>= fun y =>
      (fun r => (r.1 ∧ ¬ r.2.1) ∧ ∀ e ∈ r.2.2.2.1, Fresh r.2.2.1.2.2 e) <$>
        (A y.1).serve (nest qh ((T U false).tested μ b)) (False, (y.1, y.2, []), ∅, fun _ => none) :=
    (run_run _ _ A ()).trans (bind_map_left _ _ _)
  rw [e, Env.pr_eq_mean]
  simp only [mean_lawWith_seq, mean_lawWith_map, mean_lawWith_serve]
  refine congrArg (fun f => (mean E.start f).toReal) (funext fun s => congrArg _ (funext fun y => ?_))
  refine Tied.run (h := under E.answer ((T U true).tested μ b)) (h' := under E.answer (nest qh ((T U false).tested μ b)))
    (Rel := fun u u' => ¬ u'.1.1 ∧ u = (u'.1.2, u'.2) ∧ ¬ Asked U u.1.1.2.2) (B := fun u => Taken U u.1.1.2.2) (B' := fun u => u.1.1) ?_
    (fun x u h r hr => (under_leaves (tested_keeps μ true b x u.1 h fun _ _ _ => taken_note h) r hr).1)
    (fun x u h => under_leaves (k := nest qh ((T U false).tested μ b)) (P := fun r => r.2.1) (nest_qh μ b x _ ▸ Hop.leaves_map _ fun _ => .inl h))
    (Hop.leaves_true (A y.1.1)) (t := ((False, (y.1.1, y.1.2, []), ∅, fun _ => none), y.2)) ⟨id, rfl, fun ⟨_, _, m⟩ => nomatch m⟩ _ _ ?_ ?_ ?_
  rotate_left 2
  · exact fun r h => ind_neg fun v => v.2 h
  · exact fun r h => ind_neg fun v => v.1.2 h
  · rintro x _ ⟨⟨q, u⟩, t⟩ ⟨hq, rfl, h⟩
    by_cases hc : ∃ i, x = .inr (.inl (.act (.corrupt i)))
    · refine .bad ?_ (under_leaves (k := nest qh ((T U false).tested μ b)) (P := fun r => r.2.1) (nest_qh μ b x _ ▸ Hop.leaves_map _ fun _ => .inr hc))
      obtain ⟨i, rfl⟩ := hc
      exact under_leaves (k := (T U true).tested μ b) (P := fun r => Taken U r.2.1.2.2) ⟨i, .head _⟩
    · have same : (T U true).tested μ b x u = (T U false).tested μ b x u := by
        rcases x with _ | c | _
        exacts [rfl, congrArg (Functor.map _) (host_same _ (fun i e => hc ⟨i, by cases e; rfl⟩) _), rfl]
      have : under E.answer (nest qh ((T U false).tested μ b)) x ((q, u), t) =
          (under E.answer ((T U false).tested μ b) x (u, t)).map fun r => (r.1, (q ∨ ∃ i, x = .inr (.inl (.act (.corrupt i))), r.2.1), r.2.2) := by
        rw [under]; erw [nest_qh]; simp only [under, lawWith_map, PMF.map_comp]; rfl
      have same' : under E.answer ((T U true).tested μ b) x (u, t) = under E.answer ((T U false).tested μ b) x (u, t) :=
        congrArg (fun p => (lawWith E.answer p t).map _) same
      have keep := under_leaves (g := E.answer) (k := (T U false).tested μ b) (u := (u, t))
        (tested_keeps μ false b (P := (¬ Asked U ·)) x u h fun _ _ e => calm_note h fun i q => hc ⟨i, q ▸ e⟩)
      rw [this]; erw [same']
      refine .along _ fun r hr => ⟨rfl, not_or.2 ⟨hq, hc⟩, rfl, (keep r hr).1⟩
  · rintro ⟨a, v⟩ ⟨_, ⟨q, u⟩, t⟩ ⟨rfl, -, hq, e, h⟩
    obtain rfl : v = (u, t) := e
    simp only [fresh_eq]
    exact ind_congr ⟨fun v => ⟨⟨v.1.1, hq⟩, v.1.2⟩, fun v => ⟨⟨v.1.1, v.2⟩, mt taken_asked h⟩⟩
theorem taken (n : U.n = 1) (th : ∀ X, U.theft X = .univ) (E : Env Q R) (A) : val μ E true (Taken U) A = val μ E false (Taken U) A := by
  refine congrArg (mean E.start) (funext fun s => congrArg _ (funext fun y => ?_))
  have st (b x) (u : ((T U true).State × (T U true).Drawn) × E.σ) (h : u.1.2.1.Nonempty ∨ ∃ e, x = .inr (.inr e)) :
      ∀ r ∈ (under E.answer ((T U true).tested μ b) x u).support, r.2.1.2.1.Nonempty := fun r hr => by
    rw [(under_leaves (tested_keeps μ true b (P := fun _ => True) x u.1 trivial fun _ _ _ => trivial) r hr).2]
    rcases x with _ | _ | e
    exacts [h.resolve_right nofun, h.resolve_right nofun, Set.insert_nonempty _ _]
  have z (r : Prop × ((T U true).State × (T U true).Drawn) × E.σ) (h : r.2.1.2.1.Nonempty) :
      ind ((r.1 ∧ ∀ e ∈ r.2.1.2.1, Fresh r.2.1.1.2.2 e) ∧ Taken U r.2.1.1.2.2) = 0 :=
    ind_neg fun v => let ⟨e, m⟩ := h; not_fresh n th v.2 e (v.1.2 e m)
  refine Tied.run (Rel := Eq) (B := (·.1.2.1.Nonempty)) (B' := (·.1.2.1.Nonempty)) ?_ (fun x u h => st true x u (.inl h))
    (fun x u h => st false x u (.inl h)) (Hop.leaves_true (A y.1.1)) rfl _ _ ?_ z z
  · rintro (x | c | e) u _ rfl
    exacts [.self _ fun _ _ => ⟨rfl, rfl⟩, .self _ fun _ _ => ⟨rfl, rfl⟩, .bad (st _ _ _ (.inr ⟨e, rfl⟩)) (st _ _ _ (.inr ⟨e, rfl⟩))]
  · rintro ⟨a, u⟩ ⟨_, _⟩ ⟨rfl, -, rfl⟩; rfl
end Lone
open Lone Common in
theorem loneUser : Laws.LoneUser := fun Q R S U n th => by
  refine ⟨fun E => ⟨predicts_le n th E, fun μ A => ?_⟩,
    relays_of fun m _ => ⟨fun _ => trivial, fun x s => calls_map_call _ _ le_rfl, fun _ _ => trivial⟩,
    lifted_free (c := Scheme.quits U) (fun x s h => ⟨call x, plain_call h le_rfl, ?_⟩) (fun _ => trivial)
      (fun x s h => calls_map_call _ _ (by simpa using h)) fun _ _ => trivial⟩
  · rw [System.pseudorandom, System.pseudorandom, split, split, calm, calm, taken (U := U) μ n th]; ring
  · rcases x with x | _
    exacts [congrArg (fun p => (·, p) <$> call (Sum.inl x)) (propext (or_iff_left nofun)), (nomatch h)]
end Vrf.Core.Proof
