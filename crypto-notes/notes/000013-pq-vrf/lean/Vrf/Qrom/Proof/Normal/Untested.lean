import Vrf.Qrom.Proof.Normal.Flag
/-! # With public gaps a guesser needs no tests -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q G α β σ τ : Type} {R : Q → Type} {RG : G → Type}
/-- run_eq for a program that makes no call that o marks. -/
theorem run_eq_off {g : (x : G) → RG x} {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G RG (R x × τ)}
    (Rel : σ → τ → Prop) (o : Q → Bool)
    (step : ∀ x s t, ¬ o x → Rel s t → ∀ F F' : _ → PMF β, (∀ r s' t', Rel s' t' → F (r, s') = F' (r, t')) →
      (fixed g (h x s)).bind F = (fixed g (h' x t)).bind F')
    {f : α × σ → PMF β} {f' : α × τ → PMF β} (last : ∀ a s t, Rel s t → f (a, s) = f' (a, t)) {p : Prog Q R α} (hp : Law.Calls o p 0)
    {s t} (i : Rel s t) : (fixed g (p.serve h s)).bind f = (fixed g (p.serve h' t)).bind f' := by
  induction p generalizing s t with
  | ret a => exact (PMF.pure_bind ..).trans ((last a s t i).trans (PMF.pure_bind ..).symm)
  | draw d k ih => exact (PMF.bind_bind ..).trans ((bind_congr_support d fun b hb => ih b (hp b hb) i).trans (PMF.bind_bind ..).symm)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, fixed_seq, fixed_seq, PMF.bind_bind, PMF.bind_bind]
    exact step x s t (fun e => by simpa [e] using hp.1) i _ _ fun r s' t' j => ih r (Nat.zero_sub _ ▸ hp.2 r) j
variable {S : System Q R} (W : Valued S) (g : (x : Q) → R x)
theorem opened_deeds (l c) : System.Opened (S := S.guessing) l c ↔ System.Opened (deeds l) c :=
  ⟨fun ⟨_, a, h⟩ => ⟨_, a.filterMap _, h⟩, fun ⟨_, a, h⟩ => by
    obtain ⟨l', b, rfl⟩ := List.suffix_filterMap_iff.1 a; exact ⟨l', b, h⟩⟩
theorem opened_cons {l c} (a) (h : System.Opened (S := S) l c) : System.Opened (a :: l) c :=
  h.imp fun _ h => ⟨h.1.trans (List.suffix_cons ..), h.2⟩
/-- The act was asked for when the entry was fresh. -/
def Timely {T : System Q R} (l : T.Log) (a : T.Act) (c : T.Entry) : Prop := ∃ r l', ⟨.act a, r⟩ :: l' <:+ l ∧ System.Fresh l' c
theorem timely_cons {T : System Q R} {l : T.Log} {a c e} : Timely (e :: l) a c ↔ (e.1 = .act a ∧ System.Fresh l c) ∨ Timely l a c := by
  simp only [Timely, List.suffix_cons_iff]
  refine ⟨fun ⟨r, l', h, f⟩ => h.elim (fun h => by cases h; exact .inl ⟨rfl, f⟩) fun h => .inr ⟨r, l', h, f⟩, ?_⟩
  rintro (⟨h, f⟩ | ⟨r, l', h, f⟩)
  · obtain ⟨c, r⟩ := e; cases h; exact ⟨r, l, .inl rfl, f⟩
  · exact ⟨r, l', .inr h, f⟩
include W in
theorem fixed_foretells (s : S.guessing.State) : fixed g (S.foretells () s) =
    .pure (∃ u, Timely s.2.2 (.inr u) u.1 ∧ given g s.1 u.1 s.2.1 = some u.2) := by
  refine (fixed_anyOf g _ (fun | ⟨.act (.inr u), _⟩ :: l => System.Fresh l u.1 ∧ given g s.1 u.1 s.2.1 = some u.2 | _ => False) _
    fun c _ => ?_).trans (congrArg _ (propext ⟨?_, fun ⟨u, ⟨_, l, i, f⟩, h⟩ => ⟨_, (List.mem_tails ..).2 i, f, h⟩⟩))
  · rcases c with _ | ⟨⟨e | (a | u) | p, r⟩, l⟩ <;> first | rfl | (simp only [fixed_map, fixed_given W, PMF.pure_map]; rfl)
  · rintro ⟨_ | ⟨⟨e | (a | u) | p, r⟩, l⟩, i, h⟩ <;> first | exact h.elim | exact ⟨u, ⟨_, l, (List.mem_tails ..).1 i, h.1⟩, h.2⟩
/-- Each request for a value came when its entry was open. -/
def Late' (m : S.guessing.Log) : Prop := ∀ c y l, ⟨.output c, y⟩ :: l <:+ m → System.Opened (System.acts l) c
/-- The two logs tell one story. -/
structure Alike' (P : Prop) (l : List (S.Act × Bool)) (m : (probed W false).guessing.Log) (m' : S.guessing.Log) : Prop where
  (acts : deeds (System.acts m) = l) (acts' : deeds (System.acts m') = l)
  (asked : ∀ c, ¬ System.Opened l c → ((∀ r, ⟨.output c, r⟩ ∉ m) ↔ ∀ r, ⟨.output c, r⟩ ∉ m'))
  (timely : ∀ u, Timely m (.inr u) u.1 ↔ Timely m' (.inr u) u.1) (late : P → Late' m')
theorem Alike'.fresh {P l m m'} (h : Alike' W P l m m') (c) : System.Fresh m c ↔ System.Fresh m' c := by
  have a : System.Opened (System.acts m) c ↔ System.Opened l c := h.acts ▸ opened_deeds _ c
  have a' : System.Opened (System.acts m') c ↔ System.Opened l c := h.acts' ▸ opened_deeds _ c
  exact (and_congr_left' (a.not.trans a'.not.symm)).trans (and_congr_right fun n => h.asked c (mt a'.2 n))
theorem late_cons {m : S.guessing.Log} {e} (h : Late' m) (n : ∀ c, e.1 = .output c → System.Opened (System.acts m) c) : Late' (e :: m) :=
  fun c y l s => (List.suffix_cons_iff.1 s).elim (fun s => by cases s; exact n c rfl) (h c y l)
theorem host_left (T : System Q R) (p : Prog Q R α) (s) : (left p).serve T.host s = (·, s) <$> p :=
  (serve_via ..).trans ((congrArg (p.serve · s) (funext fun x => funext fun s => serve_call T.host (.inl x) s)).trans
    ((serve_still call p s).trans (by rw [via_self])))
theorem untested_eq (defined) (B) (hv : W.val = S.output) (hd : ∀ k c s, fixed g (Option.isSome <$> S.output k c s) = fixed g (defined k c))
    (P : Prop) (o) (ho : P → ∀ c, o (.inr (.output c)) = true) (hB : ∀ k, Law.Calls o (B k) 0) :
    fixed g (((probed W false).guessing.game (foretold W)).run B ()) =
      fixed g ((S.guessing.game fun u s => (· ∧ (P → Late' s.2.2)) <$> S.foretells u s).run ((untested W defined).run B) ()) := by
  refine (first_eq g (d := fixed g S.start) (fun y => (y.1, y.1, (y.2, []), [])) (by simp only [System.game, fixed_map, PMF.map_comp]; rfl) _).trans
    (.trans (congrArg _ (funext fun y => ?_)) (first_eq g (d := fixed g S.start) (fun y => (y.1, y.1, y.2, [])) (fixed_map ..) _).symm)
  refine (fixed_seq ..).trans (.trans ?_ ((congrArg _ (serve_nest ..)).trans (fixed_seq ..)).symm)
  have wg (k c s) : worth W g k c s = given g k c s := by rw [worth, hv]; rfl
  refine run_eq_off (σ := S.Pub × (S.σ × List (S.Act × Bool)) × (probed W false).guessing.Log)
    (τ := (S.Pub × List (S.Act × Bool)) × S.Pub × S.σ × S.guessing.Log)
    (fun s u => s.1 = y.1 ∧ u = ((y.1, s.2.1.2), y.1, s.2.1.1, u.2.2.2) ∧ Alike' W P s.2.1.2 s.2.2 u.2.2.2) o ?_ ?_ (hB _)
    ⟨rfl, rfl, rfl, rfl, by simp, by simp [Timely], fun _ _ _ _ h => by simp at h⟩
  · rintro c ⟨_, ⟨s, l⟩, m⟩ ⟨_, _, _, m'⟩ n ⟨rfl, ⟨⟩, i⟩ F F' H
    rcases c with x | c | (a | u) | (p | c) | u
    all_goals dsimp +instances only [Law.nest, untested, System.game, System.host]
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact H _ _ _ ⟨rfl, rfl, i⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact H _ _ _ ⟨rfl, rfl, i.acts, i.acts', fun c n => by simp [forall_and, i.asked c n], fun u => by simp [timely_cons, i.timely],
        fun p => absurd (ho p c) n⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact congrArg _ (funext fun r => H _ _ _ ⟨rfl, rfl, congrArg _ i.acts, congrArg _ i.acts',
        fun c n => by simpa using i.asked c (mt (opened_cons _) n), fun u => by simp [timely_cons, i.timely], fun p => late_cons (i.late p) nofun⟩)
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact H _ _ _ ⟨rfl, rfl, i.acts, i.acts', fun c n => by simpa using i.asked c n, fun u => by simp [timely_cons, i.timely, i.fresh],
        fun p => late_cons (i.late p) nofun⟩
    · simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; exact congrArg _ (funext fun r => H _ _ _ ⟨rfl, rfl, i⟩)
    · rw [serve_map, host_left]; simp only [Functor.map_map]; rw [fixed_map g _ (defined _ _), ← hd _ _ s]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      exact H _ _ _ ⟨rfl, rfl, i⟩
    · split_ifs with e <;> simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]
      · dsimp only [System.host]; simp only [left, right, via_call, via_bind, via_map, via_pure, via_via, via_ite, serve_map, fixed_map, PMF.bind_map, serve_call, serve_pure, Quantum.Borrow.past, fixed_up, fixed_call, serve_seq, serve_ite, fixed_seq, fixed_worth, fixed_given W, PMF.pure_map, PMF.pure_bind, fixed_pure, fixed_sample, comp_def, Option.elim_none, Option.elim_some, decide_eq_true_eq, PMF.bind_bind, PMF.map_bind, PMF.map_comp, point, spot, pure_bind, bind_map_left, Functor.map_map, fixed_up₂, Math.join]; simp only [e, wg, or_true, and_true]
        exact H _ _ _ ⟨rfl, rfl, i.acts, i.acts', fun c n => by simpa [show c ≠ u.2.1 from fun q => n (q ▸ e)] using i.asked c n,
          fun u => by simp [timely_cons, i.timely], fun p => late_cons (i.late p) fun c q => by
            cases q; exact (opened_deeds ..).2 (i.acts' ▸ e)⟩
      · simp only [e, false_and, or_false, and_false, decide_false]; exact H _ _ _ ⟨rfl, rfl, i⟩
  · rintro a ⟨_, ⟨s, l⟩, m⟩ ⟨_, _, _, m'⟩ ⟨rfl, ⟨⟩, i⟩
    refine (fixed_foretold W g _).trans (.trans ?_ ((fixed_map ..).trans (congrArg _ (fixed_foretells W g (y.1, s, m')))).symm)
    rw [PMF.pure_map]
    refine congrArg _ (propext ⟨fun ⟨u, l', a, f, v⟩ => ⟨⟨u, (i.timely u).1 ⟨_, l', a, f⟩, wg .. ▸ v⟩, i.late⟩, fun ⟨⟨u, t, v⟩, _⟩ => ?_⟩)
    obtain ⟨_, l', a, f⟩ := (i.timely u).2 t
    exact ⟨u, l', a, f, (wg ..).trans v⟩
theorem untested_holds : Untested := fun Q R S W E defined B hE hv hd => by
  refine ⟨congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_),
    fun hB => congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)⟩
  · simpa using untested_eq W g defined B hv (hd g) False (fun _ => false) False.elim fun k => (Prog.Calls.none _ 0).law
  · simpa [Late'] using untested_eq W g defined B hv (hd g) True _ (fun _ _ => rfl) hB
end Vrf.Qrom.Normal
