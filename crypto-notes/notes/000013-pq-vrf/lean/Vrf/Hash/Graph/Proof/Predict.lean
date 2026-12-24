import Common.Threshold.Proof.Average
import Vrf.Hash.Graph.Proof.Compute
import Vrf.Hash.Graph.Statement.Game
/-! # A predictor that reaches the nodes of an output wins with certainty -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core
variable {V Val Q ι A α β : Type} {R : Q → Type} {g : (x : Q) → R x}

/-- Under g every result meets P. -/
def Sure (g : (x : Q) → R x) (p : Prog Q R α) (P : α → Prop) : Prop := ∀ a ∈ (fixed g p).support, P a
theorem Sure.bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (h : Sure g p P)
    (k : ∀ a, P a → Sure g (f a) P') : Sure g (p >>= f) P' := fun b hb => by
  rw [fixed_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨a, ha, hb⟩ := hb; exact k a (h a ha) b hb
theorem Sure.pure {a : α} {P : α → Prop} (h : P a) : Sure g (pure a) P := fun b hb => by
  obtain rfl : b = a := by simpa [fixed_pure] using hb
  exact h
theorem Sure.of_eq {p : Prog Q R α} {a} {P : α → Prop} (e : fixed g p = .pure a) (h : P a) : Sure g p P := fun b hb => by
  obtain rfl : b = a := by simpa [e] using hb
  exact h
theorem Sure.map {p : Prog Q R α} {f : α → β} {P : α → Prop} {P' : β → Prop} (h : Sure g p P) (k : ∀ a, P a → P' (f a)) :
    Sure g (f <$> p) P' := h.bind fun a ha => .pure (k a ha)
theorem Sure.one {p : Prog Q R Prop} (h : Sure g p id) : fixed g p True = 1 := by
  rw [PMF.apply_eq_one_iff]
  obtain ⟨a, ha⟩ := (fixed g p).support_nonempty
  exact Set.eq_singleton_iff_unique_mem.2 ⟨eq_true (h a ha) ▸ ha, fun b hb => eq_true (h b hb)⟩
theorem Sure.zero {p : Prog Q R Prop} (h : Sure g p Not) : fixed g p True = 0 :=
  (PMF.apply_eq_zero_iff _ _).2 fun m => h _ m trivial
theorem const_both {p : Prog Q R Prop} (c : ENNReal) (h : ∀ g, fixed g p True = c) :
    Threshold.Witness.FixedAndRandom fun E : Env Q R => E.Pr p = c.toReal := by
  refine ⟨fun g => by simp only [Env.Pr, Env.law_fixed, h], fun _ ν => ?_⟩
  let : ∀ z, MeasurableSpace (R z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (R z) := fun _ => ⟨fun _ => trivial⟩
  simp only [Env.Pr, Env.law_random, Threshold.Witness.lazy_eq_lintegral, h, MeasureTheory.lintegral_const,
    MeasureTheory.measure_univ, mul_one]

theorem serve_left {S : System Q R} (p : Prog Q R α) (st : S.State) : (left p).serve S.host st = (·, st) <$> p := by
  induction p with
  | ret => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem mem_unionL {l : List ι} {f : ι → Finset V} {v} : v ∈ union l f ↔ ∃ j ∈ l, v ∈ f j := by simp [union]
theorem union_card {l : List ι} {f : ι → Finset V} {T : ℕ} (h : ∀ j ∈ l, (f j).card ≤ T) : (union l f).card ≤ l.length * T :=
  (Finset.card_biUnion_le_card_mul _ _ T fun j hj => h j (List.mem_toFinset.1 hj)).trans
    (Nat.mul_le_mul_right _ l.toFinset_card_le)

theorem Timely.suffix {due : List A → A → Prop} {h h'} (t : Timely due h) (s : h' <:+ h) : Timely due h' := by
  obtain ⟨l, rfl⟩ := s
  induction l with
  | nil => exact t
  | cons _ _ ih => exact ih t.2
theorem timely_true (h : List A) : Timely (fun _ _ => True) h := by
  induction h with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

namespace Plays
variable {G : HashGraph V Val ι R} {S : System Q R} {key : Finset V} {shown : A → Finset V} {exposes : A → ι → Prop}
  {due : List A → A → Prop} (P : Plays G S key shown exposes due)
/-- The requests of the predictor. -/
def asks (as : List A) (w : View V Val) : Prog (Q ⊕ S.Ask) (Two R S.Reply) (View V Val) :=
  as.foldlM (fun w a => (fun r : S.Ans (P.act a) => View.merge w (P.read a r)) <$>
    call (R := Two R S.Reply) (.inr (.act (P.act a)))) w
/-- The log holds the acts of the history h, all carried out, and no output. -/
def Logs (h : List A) (l : S.Log) : Prop := System.acts l = h.map (P.act ·, true) ∧ ∀ e r, ⟨.output e, r⟩ ∉ l
theorem Logs.fresh {i h l} (c : P.Logs h l) (t : Timely due h) (no : ∀ a ∈ h, ¬ exposes a i) : System.Fresh l (P.entry i) := by
  refine ⟨fun ⟨l', s, o⟩ => ?_, c.2 _⟩
  obtain ⟨h', s', rfl⟩ := List.suffix_map_iff.1 (c.1 ▸ s)
  exact P.closed h' i (t.suffix s') (fun a m => no a (s'.subset m)) o
theorem sure_asks {s} (as : List A) {B h pk σ l} (t : Timely due (as.reverse ++ h)) (hσ : P.holds g s h pk σ) (c : P.Logs h l) :
    Sure g ((P.asks as (view (G.val g s) B)).serve S.host (pk, σ, l)) fun r => r.2.1 = pk ∧
      P.holds g s (as.reverse ++ h) pk r.2.2.1 ∧ P.Logs (as.reverse ++ h) r.2.2.2 ∧
      r.1 = view (G.val g s) (B ∪ union as shown) := by
  induction as generalizing B h σ l with
  | nil => exact .pure ⟨rfl, hσ, c, by simp [union]⟩
  | cons a as ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at t ⊢
    rw [asks, List.foldlM_cons, serve_seq, serve_map, serve_call]
    refine Sure.bind (P := fun r => ∃ y : S.Ans (P.act a) × S.σ, P.holds g s (a :: h) pk y.2 ∧ S.done _ y.1 ∧
      r = (view (G.val g s) (B ∪ shown a), pk, y.2, ⟨.act (P.act a), y.1⟩ :: l)) ?_ ?_
    · exact Sure.map (Sure.map (P.step g s h pk σ a (t.suffix (List.suffix_append ..)).1 hσ)
        (P' := fun r => ∃ y : S.Ans (P.act a) × S.σ, P.holds g s (a :: h) pk y.2 ∧ S.done _ y.1 ∧
        P.read a y.1 = view (G.val g s) (shown a) ∧ r = (y.1, pk, y.2, ⟨.act (P.act a), y.1⟩ :: l))
        fun y hy => ⟨y, hy.1, hy.2.1, hy.2.2, rfl⟩) fun _ ⟨y, h1, d, h2, e⟩ => ⟨y, h1, d, by simp only [e, h2, view_merge]⟩
    · rintro _ ⟨y, h1, d, rfl⟩ r hr
      obtain ⟨e1, e2, e3, e4⟩ := ih t h1 (l := ⟨.act (P.act a), y.1⟩ :: l)
        ⟨congrArg₂ List.cons (congrArg _ d) c.1, fun e r m => (List.mem_cons.1 m).elim nofun (c.2 e r)⟩ r hr
      exact ⟨e1, e2, e3, e4.trans (by congr 1; simp [union])⟩
/-- The run of the predictor under g, up to its guess y at the output y'. -/
theorem sure_run (as : List A) (t : Timely due as.reverse) (W : Finset V) (i : ι) {C : Prop → Prop} (h : ∀ s l y y',
    P.Logs as.reverse l → y ∈ (fixed g (P.out i (View.only (G.pub ∪ G.reads i)
      (G.fill g (G.sorted W) (view (G.val g s) (key ∪ union as shown)))))).support →
    fixed g (P.out i (view (G.val g s) (G.pub ∪ G.reads i))) = .pure y' →
    C ((System.Fresh l (P.entry i) ∧ some y' = some y) ∨ False)) :
    Sure g ((S.game (S.predicts 1)).run (P.predictor as W i) ()) C := by
  refine Sure.bind (Sure.map (P.start g) (P' := fun y => ∃ s pk σ, P.holds g s [] pk σ ∧
    P.readKey pk = view (G.val g s) key ∧ y = (pk, pk, σ, [])) fun y ⟨s, h1, h2⟩ => ⟨s, _, _, h1, h2, rfl⟩) ?_
  rintro _ ⟨s, pk, σ, h1, h2, rfl⟩
  refine Sure.bind (P := fun r => r.2.1 = pk ∧ P.holds g s (as.reverse ++ []) pk r.2.2.1 ∧ P.Logs (as.reverse ++ []) r.2.2.2 ∧
      ∃ y ∈ (fixed g (P.out i (View.only (G.pub ∪ G.reads i)
      (G.fill g (G.sorted W) (view (G.val g s) (key ∪ union as shown)))))).support, r.1 = [(P.entry i, y)]) ?_ ?_
  · show Sure g ((P.asks as (P.readKey pk) >>= _).serve S.host (pk, σ, [])) _
    rw [serve_seq, h2]
    refine (P.sure_asks as (by simpa using t) h1 ⟨rfl, by simp⟩).bind ?_
    rintro ⟨w, st⟩ ⟨e1, e2, e3, rfl⟩
    simp only [serve_seq, serve_left, serve_pure]
    refine (Sure.of_eq (fixed_map (G.fixed_compute ..) _) rfl).bind ?_
    rintro _ rfl
    rw [bind_map_left]
    exact Sure.bind (fun _ m => m) fun y m => .pure ⟨e1, e2, e3, y, m, rfl⟩
  · rintro ⟨_, _, σ', l⟩ ⟨rfl, e2, e3, y, hy, rfl⟩
    obtain ⟨y', h3, h4⟩ := P.output g s _ _ _ i e2
    exact .of_eq ((fixed_seq (fixed_map h3 _) _).trans rfl) (h s l y y' (by simpa using e3) hy h4)
theorem wins (as : List A) (W : Finset V) (i : ι) (t : Timely due as.reverse) (no : ∀ a ∈ as, ¬ exposes a i)
    (hW : G.Derives (key ∪ union as shown) W)
    (hi : G.pub ∪ G.reads i ⊆ key ∪ union as shown ∪ W) : Wins (P.predictor as W i) :=
  const_both 1 fun g => Sure.one <| P.sure_run as t W i fun s _ y y' c m e => .inl ⟨c.fresh P t (by simpa using no), by
    rw [((G.filled_has g s hW (has_view _ _)).mono hi).only, e] at m; simpa [eq_comm] using m⟩
/-- A predictor that misses a node v loses under g, if a view without v gives a wrong output. -/
theorem misses (as : List A) (W : Finset V) (i : ι) (t : Timely due as.reverse) (v : V) (hv : v ∉ key ∪ union as shown ∪ W) (g)
    (h : ∀ s w y, w v = none → fixed g (P.out i (view (G.val g s) (G.pub ∪ G.reads i))) = .pure y →
      y ∉ (fixed g (P.out i w)).support) : ¬ Wins (P.predictor as W i) := fun w => by
  have := w.1 g
  rw [Finset.mem_union, not_or] at hv
  simp only [System.chance, Env.Pr, Env.law_fixed, Sure.zero (P.sure_run as t W i fun s _ y y' _ m e c => h s _ y' (by
    simp [View.only, G.filled_out g W _ hv.2, view, hv.1]) e (Option.some.inj (c.resolve_right id).2 ▸ m))] at this
  simp at this

theorem left_calls {p : Prog Q R α} {n} (h : p.Calls (fun _ => true) n) :
    (left p : Prog (Q ⊕ S.Ask) (Two R S.Reply) α).Calls Sum.isLeft n ∧
    (left p : Prog (Q ⊕ S.Ask) (Two R S.Reply) α).Calls Sum.isRight 0 := by
  induction p generalizing n with
  | ret => exact ⟨trivial, trivial⟩
  | draw p k ih => exact ⟨fun b => (ih b (h b)).1, fun b => (ih b (h b)).2⟩
  | ask x k ih => exact ⟨⟨h.1, fun r => (ih r (h.2 r)).1⟩, le_rfl, fun r => (ih r (h.2 r)).2⟩
theorem asks_calls (as : List A) (w) : (P.asks as w).Calls Sum.isLeft 0 ∧ (P.asks as w).Calls Sum.isRight as.length := by
  induction as generalizing w with
  | nil => exact ⟨trivial, trivial⟩
  | cons a as ih => exact ⟨⟨le_rfl, fun _ => (ih _).1⟩, by simp, fun _ => (ih _).2⟩
theorem costs (as : List A) (W : Finset V) (i : ι) {q r} (hq : W.card + P.cost ≤ q) (hr : as.length ≤ r) :
    Costs (P.predictor as W i) q r := fun _ =>
  ⟨.bind_le (P.asks_calls ..).1 (fun _ => .bind (left_calls (G.compute_calls ..)).1 fun _ =>
      .bind (left_calls (P.calls ..)).1 fun _ => .pure _ 0) (by omega),
   .bind_le (P.asks_calls ..).2 (fun _ => .bind (left_calls (G.compute_calls ..)).2 fun _ =>
      .bind (left_calls (P.calls ..)).2 fun _ => .pure _ 0) (by omega)⟩
end Plays
end Vrf.Hash.Graph
