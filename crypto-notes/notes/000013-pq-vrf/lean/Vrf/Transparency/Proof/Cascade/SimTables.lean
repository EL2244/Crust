import Vrf.Transparency.Proof.Cascade.SimOrigins
import Vrf.Transparency.Proof.Cascade.Privacy
import Vrf.Transparency.Proof.Cascade.Counts
/-! # The common server against the real server and against the simulator, on fixed tables -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System Vrf.Core.Proof
open Common hiding right
open scoped ENNReal
variable {Q J α β σ τ : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool}
  (tag : Fin N → S.PK → J) (μ : PMF S.In) (g : (x : Q) → R x) (k : Fin N → S.PK) (plain' : ∀ pk k x, NoDraw (S.eval pk k x))

/-- A bound between two programs on a random oracle follows from the bound on each table. -/
theorem ro_le {Z Y : Type} (μ : PMF Y) {p p' : Prog Z (fun _ => Y) Prop} (h : ∀ G, mean (fixed G p) ind ≤ mean (fixed G p') ind) :
    mean (lawWith (ro fun _ => μ) p fun _ => none) (fun r => ind r.1) ≤ mean (lawWith (ro fun _ => μ) p' fun _ => none) fun r => ind r.1 := by
  have e (p : Prog Z (fun _ => Y) Prop) : mean (lawWith (ro fun _ => μ) p fun _ => none) (fun r => ind r.1) =
      .ofReal ((Env.random fun _ => μ).Pr p) := by rw [Env.ofReal_pr, Env.law_true]; symm; exact mean_pure ..
  rw [e, e]
  exact ENNReal.ofReal_le_ofReal (pr_le (whole_tabled (whole_random _) _) fun G => by simpa only [mean_ind_true] using h G)
theorem fixed_rel {C : Type} {A : C → Type} {h : (x : C) → σ → Prog Q R (A x × σ)} {h' : (x : C) → τ → Prog Q R (A x × τ)} {Rel : σ → τ → Prop}
    (st : ∀ x s t, Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (fixed g (h x s)) (fixed g (h' x t)))
    (p : Prog C A α) {s t} (i : Rel s t) : Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (fixed g (p.serve h s)) (fixed g (p.serve h' t)) := by
  intro F F' one le
  rw [fixed_serve, fixed_serve, one_mul, add_zero]
  exact mean_lawWith_rel (Bad := fun _ => False) (Dead := fun _ => False) (fun _ _ => False.elim) (fun _ _ => False.elim)
    (fun x s t i => (st x s t i).mono (fun _ _ h => .inr (.inr h)) le_rfl le_rfl) one (fun _ => False.elim) (fun _ => False.elim)
    (fun a s t i => le _ _ ⟨rfl, i⟩) p i
theorem fixed_le {C : Type} {A : C → Type} {h : (x : C) → σ → Prog Q R (A x × σ)} {h' : (x : C) → τ → Prog Q R (A x × τ)} (Rel : σ → τ → Prop)
    {p : Prog C A α} {s t F F'} (i : Rel s t) (one : ∀ r, F r ≤ 1) (le : ∀ a s t, Rel s t → F (a, s) ≤ F' (a, t))
    (st : ∀ x s t, Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (fixed g (h x s)) (fixed g (h' x t))) :
    mean (fixed g (p.serve h s)) F ≤ mean (fixed g (p.serve h' t)) F' := by
  simpa using fixed_rel g st p i F F' one fun ⟨a, s⟩ ⟨_, t⟩ h => by obtain ⟨rfl, i⟩ := h; exact le a s t i

/-! ## The real server -/
def book (t : Desk S.In N × List S.In) : Books S.In (Cell S J) N := ⟨t.1.gen, t.2, t.1.named, t.1.looked, [], t.1.stolen, none, [], []⟩
def unlog (t : Books S.In (Cell S J) N) : Books S.In (Cell S J) N := { t with hashed := [] }
theorem truly_left (p : Prog _ (Below S N asked J) α) : (left p).via (truly asked tag k) = p := by
  rw [Core.left, via_via]; exact via_self p
include plain' in
theorem tell_silent (G : Cell S J → S.In) (l s) : fixed G (((tell asked tag k l).via (truly asked tag k)).serve (flat g bh) s) = .pure ((), s) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨_, e⟩ := silent (asked := asked) tag g k plain' G r.1 r.2.1 s
    simp only [tell, via_bind, truly_left, via_call, truly, serve_seq, fixed_seq, serve_pure, fixed_pure, PMF.pure_bind]
    erw [e, PMF.pure_bind, ih]
theorem chain_succ (a x) (j : Fin N) : chain asked tag k a x (j + 1) =
    chain asked tag k a x j >>= fun l => (· :: l) <$> step asked tag k a j (last x l) := by simp only [chain, dif_pos j.2]
variable [NeZero N]
include plain' in
theorem real_le (A : Attacker S N J) (ψ : Prop → Prop) (s) :
    mean (lawWith (world tag μ g k (Keys S N asked).bare.host false) (run asked tag k false (plain A)) (s, fun _ => none))
      (fun r => ind (ψ r.1.1)) ≤ mean (lawWith (under (ro fun _ => μ) (flat g bh))
        (((A k).serve (mid asked tag k) (⟨0, [], [], [], []⟩, [])).via (truly asked tag k)) (s, fun _ => none)) fun r => ind (ψ r.1.1) := by
  rw [← lawWith_via]
  refine le_of_eq_of_le ?_ ((ro_le μ (p := (ψ ·.1.1) <$> ((run asked tag k false (plain A)).via (back asked tag μ k false)).serve (flat g bh) s)
    (p' := (ψ ·.1.1) <$> (((A k).serve (mid asked tag k) (⟨0, [], [], [], []⟩, [])).via (truly asked tag k)).serve (flat g bh) s)
    fun G => ?_).trans_eq ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)))
  · symm; exact (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
  simp only [run, plain, serve_via, via_serve, fixed_map, mean_map]
  erw [serve_serve_pair _ _ (A k), serve_serve_pair _ _ (A k), fixed_map, fixed_map, mean_map, mean_map]
  refine fixed_le G (fun (u : Books S.In (Cell S J) N × _) (v : (Desk S.In N × List S.In) × _) =>
    unlog u.1 = book v.1 ∧ u.2 = v.2) ⟨rfl, rfl⟩ (fun _ => ind_le_one _) (fun _ _ _ _ => by rfl) ?_
  rintro c ⟨⟨gen, labels, named, looked, barred, stolen, first, hashed, hidden⟩, s⟩ ⟨⟨d, l⟩, _⟩ ⟨e, rfl⟩
  simp only [book, unlog, Books.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := e
  refine (Coupled.of_map (f := fun r => (r.1, unlog r.2.1, r.2.2)) (g := fun r => (r.1, book r.2.1, r.2.2))
    (.of_eq ?_)).mono (fun a b h => ⟨congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩) le_rfl le_rfl
  rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [serve_call, front, mid, List.not_mem_nil, false_or, if_false,
    Option.not_mem_none, false_imp_iff, implies_true, and_true, serve_pure]
  all_goals try split_ifs
  all_goals simp only [via_map, via_bind, via_pure, via_left, truly_left, via_call, truly, serve_map, serve_seq, serve_pure, fixed_map,
    fixed_seq, fixed_pure, PMF.map_comp, PMF.pure_map, tell_silent tag g k plain', PMF.pure_bind, chain_succ, PMF.map_bind]
  all_goals rfl

/-! ## The simulator -/
omit [NeZero N]
/-- The same keys, and no fewer fresh entries. -/
def Fresher (s s' : (Keys S N asked).State) : Prop := bare s = bare s' ∧ ∀ e, Fresh s.2.2 e → Fresh s'.2.2 e
theorem host_bh (c) (s : (Keys S N asked).State) : (Keys S N asked).host (.inr c) s =
    (fun r => (r.1, r.2.1, r.2.2, (Keys S N asked).note c r.1 s.2.2)) <$> bh (.inr c) (bare s) := by
  rcases c with e | a | p
  · symm; exact Functor.map_map ..
  · symm; exact Functor.map_map ..
  · exact p.elim
theorem fresh_still {l l' : (Keys S N asked).Log} {c r e} (i : Fresh l e → Fresh l' e) (f : Fresh ((Keys S N asked).note c r l) e) :
    Fresh ((Keys S N asked).note c r l') e := by
  rcases c with e' | a | p
  · exact fresh_output.2 ⟨i (fresh_output.1 f).1, (fresh_output.1 f).2⟩
  · obtain ⟨f, n⟩ := fresh_act.1 f
    refine fresh_act.2 ⟨i f, fun ⟨l', s, o⟩ => (List.suffix_cons_iff.1 s).elim (fun q => ?_) fun s => (i f).1 ⟨l', s, o⟩⟩
    subst q
    rcases o with ⟨m, s, t⟩ | ⟨x, a', m, t⟩
    · rcases List.suffix_cons_iff.1 s with q | s
      · exact n ⟨_, List.suffix_refl _, .inl ⟨_, by rw [(List.cons.inj q).1], trivial⟩⟩
      · exact (i f).1 ⟨_, List.suffix_refl _, .inl ⟨m, s, t⟩⟩
    · rcases List.mem_cons.1 m with q | m
      · exact n ⟨_, List.suffix_refl _, .inr ⟨x, a', q ▸ .head _, t⟩⟩
      · exact (i f).1 ⟨_, List.suffix_refl _, .inr ⟨x, a', m, t⟩⟩
  · exact p.elim
theorem fresher_run (G : Cell S J → S.In) (p : Prog _ (Below S N asked J) α) {s s'} (i : Fresher s s') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Fresher r.2 r'.2) 1 0 (fixed G (p.serve (flat g (Keys S N asked).host) s))
      (fixed G (p.serve (flat g (Keys S N asked).host) s')) := by
  refine fixed_rel G ?_ p i
  rintro ((x | c) | z) s s' i
  · simp only [flat, System.host, fixed_sample, fixed_map, fixed_call, PMF.pure_map]; exact .pure ⟨rfl, i⟩
  · simp only [flat, fixed_sample, host_bh, fixed_map, i.1]
    exact coupled_both _ fun r _ => ⟨rfl, rfl, fun e => fresh_still (i.2 e)⟩
  · exact .pure ⟨rfl, i⟩
/-- Code with no act only closes entries. -/
theorem no_act (G : Cell S J → S.In) {p : Prog _ (Below S N asked J) α} (h : Law.Calls (· matches .inl (.inr (.act _))) p 0) (s) :
    ∀ r ∈ (fixed G (p.serve (flat g (Keys S N asked).host) s)).support, Fresher r.2 s := by
  rw [fixed_serve]
  intro r m
  refine (lawWith_inv_calls (Inv := fun n s' => n = 0 ∧ Fresher s' s) ?_ h ⟨rfl, rfl, fun _ => id⟩ r m).elim fun _ => And.right
  rintro ((x | e | a | p) | z) s' _ l ⟨rfl, i⟩ r m
  · simp only [flat, System.host, fixed_sample, fixed_map, fixed_call, PMF.pure_map, PMF.mem_support_pure_iff] at m; exact m ▸ ⟨rfl, i⟩
  · simp only [flat, System.host, fixed_sample, fixed_map] at m
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨rfl, i.1, fun e f => i.2 e (fresh_output.1 f).1⟩
  · cases l
  · exact p.elim
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, i⟩
theorem chain_no_act (set x n) : Law.Calls (· matches .inl (.inr (.act _))) (patched asked set (chain asked tag k none x n)) 0 := by
  refine Hop.calls_via (k := 1) (n := 0) (c := (· matches .inl (.inr (.act _)))) ?_ ?_
  · induction n with
    | zero => trivial
    | succ n ih => exact Hop.calls_add (m := 0) ih fun _ => by split; exacts [⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, trivial]
  · rintro (c | z)
    · exact Hop.calls_call _ (one_mul _).ge
    · dsimp only; cases set z
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem feigned_left (p : Prog _ (Below S N asked J) α) (set) :
    (left p).serve (feigned asked tag μ k) set = (·, set) <$> patched asked set p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask c p ih =>
    change ((·, set) <$> patched asked set (call c)) >>= (fun r => (left (p r.1)).serve (feigned asked tag μ k) r.2) =
      (·, set) <$> (_ >>= fun r => patched asked set (p r))
    rw [bind_map_left, _root_.map_bind, patched, via_call]; exact bind_congr ih
theorem feigned_tell (l set) : (tell asked tag k l).serve (feigned asked tag μ k) set = ((), ·) <$> l.foldlM (learn asked tag k) set := by
  induction l generalizing set with
  | nil => rfl
  | cons r l ih => simp only [tell, serve_seq, feigned_left, serve_call, feigned, bind_map_left, ih, List.foldlM_cons, learn,
      _root_.map_bind, LawfulMonad.bind_assoc]
/-- The common server on the feigned hash, and the directory on the simulator, as code on `H`. -/
abbrev midHost := nest (nest (mid asked tag k) (feigned asked tag μ k)) (flat g (Keys S N asked).host)
abbrev simHost := nest (nest leaks (simulator asked tag μ k)) (flat g (Keys S N asked).host)
def Alike (u : ((Desk S.In N × List S.In) × (Cell S J → Option S.In)) × (Keys S N asked).State)
    (v : (Desk S.In N × List S.In × (Cell S J → Option S.In)) × (Keys S N asked).State) : Prop :=
  u.1.1.1 = v.1.1 ∧ (u.1.1.2, u.1.2) = v.1.2 ∧ Fresher u.2 v.2
theorem sim_step (G : Cell S J → S.In) (c u v) (i : Alike u v) : Coupled (fun r r' => r.1 = r'.1 ∧ Alike r.2 r'.2) 1 0
    (fixed G (midHost (asked := asked) tag μ g k c u)) (fixed G (simHost tag μ g k c v)) := by
  revert c u v
  simp only [nest, serve_map, fixed_map]
  rintro c ⟨⟨⟨d, l⟩, set⟩, s⟩ ⟨⟨_, _⟩, s'⟩ ⟨rfl, rfl, i⟩
  by_cases hid : ∃ x, c = .insert x ∧ x ∉ d.named ∧ ¬ (x ∈ d.looked ∨ d.gen ∈ d.stolen)
  · obtain ⟨x, rfl, a, b⟩ := hid
    simp only [mid, leaks, if_neg a, if_neg b, serve_seq, serve_map, feigned_left, serve_call, feigned, simulator, Option.elim, fixed_map,
      fixed_seq, serve_sample, fixed_sample, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def]
    intro F F' one le
    rw [mean_bind]
    refine mean_le _ fun r m => coupled_both μ (fun y _ => ?_) F F' one le
    have j := no_act g G (chain_no_act tag k set x d.gen) s r m
    exact ⟨rfl, rfl, rfl, j.1.trans i.1, fun e f => i.2 e (j.2 e f)⟩
  have e : (mid asked tag k c (d, l)).serve (feigned asked tag μ k) set =
      (fun r => ((r.1.1, r.1.2, r.2.1), r.2.2)) <$> (leaks c d).serve (simulator asked tag μ k) (l, set) := by
    rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [mid, leaks]
    all_goals try split_ifs with a b
    on_goal 5 => exact absurd ⟨_, rfl, a, b⟩ hid
    all_goals simp only [serve_map, serve_seq, serve_call, serve_pure, feigned_left, feigned_tell, feigned, simulator, Functor.map_map,
      map_pure, Option.elim, bind_map_left, _root_.map_bind]
    all_goals rfl
  simp only [e, serve_map, fixed_map, PMF.map_comp]
  exact .map ((fresher_run g G _ i).mono (fun a b h => ⟨congrArg (·.1.1) h.1, congrArg (·.1.2) h.1, congrArg (·.2) h.1, h.2⟩) le_rfl le_rfl)
variable [NeZero N]
theorem le_simulated (p : Prog (Calls S N J) (Reply S N) α) (ψ : α → Prop) (s) :
    mean (lawWith (under (under (logged μ g) (feigned asked tag μ k)) (mid asked tag k)) p ((⟨0, [], [], [], []⟩, []), fun _ => none, s, fun _ => none))
      (fun r => ind (ψ r.1)) ≤ mean (lawWith (logged μ g) (Prod.fst <$> (Prod.fst <$> p.serve leaks ⟨0, [], [], [], []⟩).serve
        (simulator asked tag μ k) ([], fun _ => none)) (s, fun _ => none)) fun r => ind (ψ r.1) := by
  refine le_of_eq_of_le ?_ ((ro_le μ (p := (fun r => ψ r.1.1.1) <$> ((p.serve (mid asked tag k) (⟨0, [], [], [], []⟩, [])).serve
    (feigned asked tag μ k) fun _ => none).serve (flat g (Keys S N asked).host) s)
    (p' := (fun r => ψ r.1) <$> (Prod.fst <$> (Prod.fst <$> p.serve leaks ⟨0, [], [], [], []⟩).serve (simulator asked tag μ k)
      ([], fun _ => none)).serve (flat g (Keys S N asked).host) s) fun G => ?_).trans_eq ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)))
  · simp only [mean_lawWith_map, mean_lawWith_serve]
  simp only [serve_serve_pair _ _ p, serve_map, fixed_map, mean_map]
  refine fixed_le G (Alike (asked := asked)) (by exact ⟨rfl, rfl, rfl, fun _ => id⟩) (fun _ => ind_le_one _) (fun _ _ _ _ => by rfl) ?_
  simpa only [nest, serve_map] using sim_step tag μ g k G
end Vrf.Transparency.Cascade
