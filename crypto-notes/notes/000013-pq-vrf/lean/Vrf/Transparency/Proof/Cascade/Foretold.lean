import Vrf.Transparency.Proof.Cascade.SimTables
import Vrf.Core.Proof.Requests
/-! # A call of `H` at the value of a fresh entry is a right guess in time -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System Vrf.Core.Proof
open Common hiding right
open scoped ENNReal
variable {Q J α β σ τ : Type} {R : Q → Type}

/-! ## Logs with guesses -/
section
variable {T : System Q R}
def strip (l : T.guessing.Log) : T.Log := l.filterMap fun
  | ⟨.output e, r⟩ => some ⟨.output e, r⟩ | ⟨.act (.inl a), r⟩ => some ⟨.act a, r⟩ | ⟨.act (.inr _), _⟩ => none
  | ⟨.peek p, r⟩ => some ⟨.peek p, r⟩
theorem acts_strip (l : T.guessing.Log) : acts (strip l) = (acts l).filterMap fun a => a.1.getLeft?.map (·, a.2) := by
  induction l with
  | nil => rfl
  | cons c l ih => rcases c with ⟨e | (a | a) | p, r⟩; exacts [ih, congrArg (_ :: ·) ih, ih, ih]
theorem fresh_strip {l : T.guessing.Log} {e} (h : Fresh (strip l) e) : Fresh (S := T.guessing) l e :=
  ⟨fun ⟨_, s, o⟩ => h.1 ⟨_, acts_strip l ▸ s.filterMap _, o⟩, fun r m => h.2 r (List.mem_filterMap.2 ⟨_, m, rfl⟩)⟩
def stripped (s : T.guessing.State) : T.State := (s.1, s.2.1, strip s.2.2)
theorem serve_plain (p : Prog _ (Two R T.Reply) α) (s : T.guessing.State) : (fun r => (r.1, stripped r.2)) <$>
    (p.via fun c => Prod.fst <$> (T.hands 0).host c ()).serve T.guessing.host s = p.serve T.host (stripped s) := by
  rw [serve_via]
  refine serve_abs stripped ?_ p s
  rintro (x | e | a | p) s <;> simp only [System.hands, Functor.map_map, serve_map, serve_call, System.host] <;> rfl
theorem log_grows (g : (x : Q) → R x) (p : Prog _ (Two R T.Reply) α) (s : T.State) :
    ∀ r ∈ (fixed g (p.serve T.host s)).support, s.2.2 <:+ r.2.2.2 := by
  rw [fixed_serve]
  refine lawWith_inv (Inv := fun u : T.State => s.2.2 <:+ u.2.2) ?_ p List.suffix_rfl
  rintro (x | e | a | p) u i r m <;> simp only [System.host, fixed_map] at m <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exacts [i, i.trans (List.suffix_cons ..), i.trans (List.suffix_cons ..), i]
end
theorem coupled_supp {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') :
    Coupled (fun a b => Rel a b ∧ a ∈ p.support ∧ b ∈ p'.support) 1 0 p p' := fun F F' one le => by
  have := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ p'.support then F' b else 1)
    (fun a => by split; exacts [one a, zero_le]) fun a b r => by
      split_ifs with x y
      exacts [le a b ⟨r, x, y⟩, one a, zero_le, zero_le]
  rwa [mean_congr p fun a m => if_pos m, mean_congr p' fun a m => if_pos m] at this
theorem flat_left {C Z Y : Type} {A : C → Type} (μ : PMF Y) (g : (x : Q) → R x) (h : (c : C) → σ → Prog Q R (A c × σ)) (p : Prog C A α) (s P) :
    lawWith (under (ro fun _ : Z => μ) (flat g h)) (left p) (s, P) = (fixed g (p.serve h s)).map fun r => (r.1, r.2, P) := by
  rw [Core.left, lawWith_via, fixed_serve]
  exact (lawWith_abs (·, P) (fun c s => by simp only [lawWith_call, under, flat, lawWith_sample, PMF.map_comp]; rfl) p s).symm

/-! ## The keys, with a flag for each generation -/
variable {S : Scheme Q R} {N : ℕ} {asked : Bool}
  (tag : Fin N → S.PK → J) (μ : PMF S.In) (g : (x : Q) → R x) (k : Fin N → S.PK) (sk : Fin N → S.SK)
abbrev Told (S : Scheme Q R) (N : ℕ) (asked : Bool) (J : Type) := Two (Below S N asked J) fun _ : Cell S J => Unit
def NamesAt (s : (Keys S N asked).State) (z : Cell S J) (j : Fin N) : Prop := Fresh s.2.2 (j, z.2.1) ∧ value g k sk (j, z.2.1) = z.2.2
def marked : (c : _) → (Keys S N asked).State × (Fin N → Prop) →
    Prog (Cell S J) (fun _ => S.In) (Told S N asked J c × (Keys S N asked).State × (Fin N → Prop))
  | .inl c, u => (fun r => (r.1, r.2, u.2)) <$> flat g (Keys S N asked).host c u.1
  | .inr z, u => pure ((), u.1, fun j => u.2 j ∨ NamesAt g k sk u.1 z j)
theorem marked_left (p : Prog _ (Below S N asked J) α) (s w) :
    (left p).serve (marked g k sk) (s, w) = (fun r => (r.1, r.2, w)) <$> p.serve (flat g (Keys S N asked).host) s := by
  rw [Core.left, serve_via]
  exact (serve_abs (·, w) (fun c s => by rw [serve_call]; rfl) p s).symm
/-- A host on the attacker's calls, with the flags. -/
def flags (h : (c : Calls S N J) → σ × (Keys S N asked).State → Prog (Cell S J) (fun _ => S.In) (Reply S N c × σ × (Keys S N asked).State))
    (c) (u : σ × (Keys S N asked).State × (Fin N → Prop)) :=
  (fun r => (r.1, r.2.1, r.2.2, fun j => u.2.2 j ∨ ∃ z, c = .hash z ∧ NamesAt g k sk u.2.1 z j)) <$> h c (u.1, u.2.1)
theorem told_eq : nest (nest leaks (telling asked tag μ k)) (marked g k sk) = flags g k sk (simHost tag μ g k) := by
  funext c ⟨⟨d, l⟩, s, w⟩
  rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [flags, nest, leaks]
  all_goals try split_ifs
  all_goals simp only [serve_map, serve_seq, serve_call, serve_pure, telling, marked_left, Functor.map_map, map_pure, pure_bind, reduceCtorEq,
    false_and, exists_false, or_false, Core.right, via_call, marked, Call.hash.injEq, exists_eq_left']
theorem flags_le (p : Prog (Calls S N J) (Reply S N) α) {u v s} (i : Alike (u, s) (v, s)) :
    mean (lawWith (ro fun _ => μ) (p.serve (flags g k sk (midHost tag μ g k)) (u, s, fun _ => False)) fun _ => none)
      (fun r => ind (∃ j, r.1.2.2.2 j)) ≤ ∑ j, mean (lawWith (ro fun _ => μ) (((p.serve leaks v.1).serve (telling asked tag μ k) v.2).serve
        (marked g k sk) (s, fun _ => False)) fun _ => none) fun r => ind (r.1.2.2 j) := by
  refine le_trans ?_ (mean_ind_exists_le ..)
  refine le_of_eq_of_le (by symm; exact mean_lawWith_map ..) ((ro_le μ
    (p := (fun r => ∃ j, r.2.2.2 j) <$> p.serve (flags g k sk (midHost tag μ g k)) (u, s, fun _ => False))
    (p' := (fun r => ∃ j ∈ Finset.univ, r.2.2 j) <$> ((p.serve leaks v.1).serve (telling asked tag μ k) v.2).serve
      (marked g k sk) (s, fun _ => False)) fun G => ?_).trans_eq (mean_lawWith_map ..))
  simp only [serve_serve_pair _ _ p, serve_map, fixed_map, mean_map]
  refine fixed_le G (fun (a : _ × (Keys S N asked).State × (Fin N → Prop)) (b : _ × (Keys S N asked).State × (Fin N → Prop)) =>
    Alike (a.1, a.2.1) (b.1, b.2.1) ∧ ∀ j, a.2.2 j → b.2.2 j) (by exact ⟨i, fun _ => id⟩) (fun _ => ind_le_one _)
    (fun _ _ _ i => by exact ind_mono fun ⟨j, w⟩ => ⟨j, Finset.mem_univ j, i.2 j w⟩) fun c a b i => ?_
  have e := congrFun (congrFun (told_eq tag μ g k sk) c) b
  simp only [nest, serve_map] at e
  rw [e, flags, flags, fixed_map, fixed_map]
  exact .map ((sim_step tag μ g k G c _ _ i.1).mono (fun r r' e => ⟨e.1, e.2, fun j =>
    Or.imp (i.2 j) fun ⟨z, e, f, v⟩ => ⟨z, e, i.1.2.2.2 _ f, v⟩⟩) le_rfl le_rfl)
def Won (t : Fin N) (l : (One S asked).guessing.Log) : Prop :=
  ∃ u v l', ⟨.act (.inr ((0, u), v)), ()⟩ :: l' <:+ l ∧ Fresh l' (0, u) ∧ value g k sk (t, u) = some v
variable {k sk} (plain' : ∀ pk k x, NoDraw (S.eval pk k x)) (total : ∀ pk k x, Leaves (· ≠ none) (S.eval pk k x))
include plain'
theorem won_foretells {t s} {u : (One S asked).guessing.State} (h : Held k sk (bare s))
    (e : stripped u = Many.solo (U := users S N asked) t s) (w : Won g k sk t u.2.2) : 1 ≤ fixed g ((One S asked).foretells () u) True := by
  obtain ⟨x, v, l, m, f, y⟩ := w
  have out (c : Fin 1 × S.In) : fixed g ((One S asked).output u.1 c u.2.1) = .pure (value g k sk (t, c.2)) := by
    rw [show u.1 = _ from congrArg (·.1) e, show u.2.1 = _ from congrArg (·.2.1) e]
    exact fixed_output (asked := asked) g plain' h (t, c.2)
  rw [System.foretells, fixed_anyOf g _ (fun | ⟨.act (.inr c), _⟩ :: l => Fresh l c.1 ∧ value g k sk (t, c.1.2) = some c.2 | _ => False),
    PMF.pure_apply, if_pos (eq_true ⟨_, (List.mem_tails ..).2 m, f, y⟩).symm]
  rintro (_ | ⟨⟨e | (a | a) | p, r⟩, l⟩) -
  on_goal 4 => erw [fixed_map, out, PMF.pure_map]
  all_goals rfl
include total
theorem marked_le (t : Fin N) (p : Prog _ (Told S N asked J) α) {s} {u : (One S asked).guessing.State} (κ) (h : Held k sk (bare s))
    (e : stripped u = Many.solo (U := users S N asked) t s) :
    mean (lawWith (ro fun _ => μ) (p.serve (marked g k sk) (s, fun _ => False)) fun _ => none) (fun r => ind (r.1.2.2 t)) ≤
      mean (fixed g ((aside (fun _ => μ) ((fun _ => ()) <$> p.serve (relay asked t) (Many.junked (U := users S N asked) t κ s))).serve
        (One S asked).guessing.host u)) fun r => fixed g ((One S asked).foretells () r.2) True := by
  rw [aside, fixed_aside_serve, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  refine mean_lawWith_rel (Bad := fun _ => False) (Dead := fun _ => False) (Rel := fun a b => b.1 = Many.junked (U := users S N asked) t κ a.1.1 ∧
    stripped b.2.1 = Many.solo (U := users S N asked) t a.1.1 ∧ a.2 = b.2.2 ∧ Held k sk (bare a.1.1) ∧ (a.1.2 t → Won g k sk t b.2.1.2.2))
    (fun _ _ => False.elim) (fun _ _ => False.elim) ?_ (fun _ => ind_le_one _) (fun _ => False.elim) (fun _ => False.elim)
    (fun a _ _ i => ?_) p ⟨rfl, e, rfl, h, False.elim⟩
  swap
  · exact (Classical.em _).elim (fun w => (ind_le_one _).trans (won_foretells g plain' i.2.2.2.1 i.2.1 (i.2.2.2.2 w))) fun w => (ind_neg w).trans_le zero_le
  rintro ((c | z) | ⟨j, x, v⟩) ⟨⟨s, w⟩, P⟩ ⟨_, u, _⟩ ⟨rfl, e, rfl, h, won⟩
  · simp only [under, marked, relay, flat, lawWith_map, lawWith_sample, PMF.map_comp]
    erw [flat_left, PMF.map_comp]
    refine .map ((coupled_supp (Coupled.of_map (f := fun r => (r.1, Many.junked (U := users S N asked) t κ r.2, Many.solo (U := users S N asked) t r.2))
      (g := fun r => (r.1.1, r.1.2, stripped r.2)) (.of_eq ?_))).mono (fun r r' i => .inr (.inr ⟨congrArg (·.1) i.1, (congrArg (·.2.1) i.1).symm,
        (congrArg (·.2.2) i.1).symm, rfl, fixed_leaves g (held_host h c) r i.2.1, fun q => ?_⟩)) le_rfl le_rfl)
    · rw [← fixed_map, ← fixed_map]
      erw [Many.stands_eq, nest, ← e, ← serve_plain, Functor.map_map]
    · obtain ⟨x, v, l, m, f⟩ := won q
      exact ⟨x, v, l, m.trans (log_grows g _ _ _ i.2.2), f⟩
  · simp only [under, marked, relay, flat, lawWith_map, lawWith_call, Core.right, via_call, PMF.map_comp]
    exact coupled_both _ fun r _ => .inr (.inr ⟨rfl, rfl, e, rfl, h, won⟩)
  · rcases v with _ | v
    · simp only [under, marked, relay, lawWith_pure, Option.elim, map_pure, PMF.pure_map]
      refine .pure (.inr (.inr ⟨trivial, rfl, e, rfl, h, fun q => won (q.resolve_right fun n => ?_)⟩))
      exact fixed_leaves g (total ..) _ (fixed_output (asked := asked) g plain' h (t, x) ▸ (PMF.mem_support_pure_iff ..).2 rfl) n.2
    · simp only [under, marked, relay, flat, lawWith_map, lawWith_call, Core.right, Core.left, via_call, lawWith_pure, Option.elim,
        System.host, lawWith_sample, fixed_map, fixed_pure, PMF.pure_map]
      refine .pure (.inr (.inr ⟨trivial, rfl, e, rfl, h, fun q => q.elim (fun q => ?_) fun n => ⟨x, v, _, List.suffix_rfl, fresh_strip ?_, n.2⟩⟩))
      · obtain ⟨x, v, l, m, f⟩ := won q
        exact ⟨x, v, l, m.trans (List.suffix_cons ..), f⟩
      · exact (show strip u.2.2 = _ from congrArg (·.2.2) e) ▸ Many.fresh_proj (U := users S N asked) t n.1
end Vrf.Transparency.Cascade
