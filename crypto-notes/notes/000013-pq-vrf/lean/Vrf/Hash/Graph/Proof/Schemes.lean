import Vrf.Hash.Graph.Proof.Predict
import Vrf.Hash.Graph.Statement
/-! # A graph as a scheme and as a system -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset
variable {V Val ι Q In Out : Type} {R : Q → Type} {G : HashGraph V Val ι R} {slot : In → ι}
  {out : In → View V Val → Prog Q R Out} {c : ℕ} {μ : PMF (V → Val)} {g : (x : Q) → R x}

theorem computes : Computes := fun _ _ _ _ D _ W => ⟨D.compute_calls W, fun h g s => D.compute_view g s h⟩
theorem Sure.sample {α} (p : PMF α) : Sure g (sample p) fun _ => True := fun _ _ => trivial
theorem sure_keygen (K : Finset V) : Sure g (do let s ← sample μ; pure (← G.look s K, s))
    fun y : View V Val × (V → Val) => y.1 = view (G.val g y.2) K :=
  (Sure.sample μ).bind fun s _ => .of_eq (fixed_seq (G.fixed_look g s K) _) rfl
theorem fixed_eval (o : Plain out c) (s x) : ∃ y, fixed g (do some <$> out x (← G.look s (G.pub ∪ G.reads (slot x)))) =
    .pure (some y) ∧ fixed g (out x (view (G.val g s) (G.pub ∪ G.reads (slot x)))) = .pure y :=
  let ⟨y, h⟩ := noDraw_fixed (g := g) (o x _).1
  ⟨y, (fixed_seq (G.fixed_look ..) _).trans (fixed_map h _), h⟩
theorem fixed_verify (h : G.Valid) (s x) {y} (e : fixed g (out x (view (G.val g s) (G.pub ∪ G.reads (slot x)))) = .pure y) :
    fixed g (G.verify slot out (view (G.val g s) G.pub) x (view (G.val g s) (G.proof (slot x)))) = .pure (some y) := by
  have := G.filled_has g s (h (slot x)).1 (Has.merge (sound_view _ _) (has_view (G.val g s) G.pub) (has_view _ (G.proof (slot x))))
  rw [HashGraph.verify, fixed_seq (G.fixed_compute ..), (has_view _ _).only, if_pos, (this.mono _).only, fixed_map e]
  · exact union_subset (fun _ m => by simp [m]) fun v m => by simp [((h _).2.2 v m).1]
  · exact ⟨fun v m => by simp [has_view _ _ v m], fun r m => by
      rw [this r (mem_union_right _ (mem_inter.1 m).2), has_view _ _ r (mem_inter.1 m).1]⟩
theorem sure_each {α} {p : Prog Q R α} {P : α → Prop} (h : Sure g p P) : Sure g (each 1 fun _ => p) fun k => P (k 0) :=
  h.bind fun _ ha => .pure ha

/-- The graph's scheme in Core's game. -/
def schemePlays (o : Plain out c) (pick : ι → In) (hp : ∀ i, slot (pick i) = i) (may : ι → ι → Prop) (refl : ∀ i, may i i) :
    Opens G ((G.scheme slot out μ).system (owner _ slot may)) may where
  act i := .prove 0 (pick i) ()
  entry i := (0, pick i)
  readKey k := k 0
  read _ r := r.1.getD fun _ => none
  out i := out (pick i)
  cost := c
  holds _ s _ _ σ := σ 0 = (s, s)
  calls _ w := (o _ w).2
  start g := (sure_each (sure_keygen G.pub)).map fun k hk => ⟨_, rfl, hk⟩
  step g s _ pk σ a _ h := by
    refine Sure.of_eq (fixed_map (fixed_map (G.fixed_look ..) _) _) ⟨?_, rfl, ?_⟩ <;> simp [h, hp]
  output g s _ pk σ i h := by simpa [h, hp] using fixed_eval (G := G) (slot := slot) (g := g) o s (pick i)
  closed l i _ h := by
    rintro (⟨l', s, -⟩ | ⟨x, a, m, e⟩)
    · obtain ⟨_, -, e⟩ := List.mem_map.1 (s.subset (List.mem_cons_self ..)); cases e
    · obtain ⟨j, n, q⟩ := List.mem_map.1 m
      replace n := h j n
      cases q
      rcases e with e | e
      · exact n (by rw [← hp i, ← hp j, show pick j = pick i from e]; exact refl _)
      · exact n (by simpa [hp] using e)
/-- The graph's system. -/
def systemPlays (o : Plain out c) (pick : ι → In) (hp : ∀ i, slot (pick i) = i) {A : Type} (key shown)
    (exposes : A → ι → Prop) (due) : Plays G (G.system slot out μ key shown exposes) key shown exposes due where
  act := id
  entry := pick
  readKey := id
  read _ := id
  out i := out (pick i)
  cost := c
  holds _ s _ _ σ := σ = s
  calls _ w := (o _ w).2
  start g y hy := ⟨_, rfl, sure_keygen key y hy⟩
  step g s _ pk σ a _ h := Sure.of_eq (fixed_map (G.fixed_look ..) _) ⟨h, rfl, by rw [h]; rfl⟩
  output g s _ pk σ i h := by simpa [h, hp] using fixed_eval (G := G) (slot := slot) (g := g) o s (pick i)
  closed l i _ h := fun ⟨a, m, e⟩ => let ⟨b, n, q⟩ := List.mem_map.1 m; h b n (by cases q; exact hp i ▸ e)

theorem schemes : Schemes := fun _ _ _ _ _ _ _ G slot out c μ h o => by
  refine ⟨fun x => const_both 0 fun g => Sure.zero ((sure_keygen G.pub).bind fun k hk => ?_), fun pk x π => ?_,
    fun pick hp => ⟨fun may r => ⟨schemePlays o pick hp may r, rfl, fun _ => ⟨rfl, rfl⟩⟩,
      fun _ key shown ex due => ⟨systemPlays o pick hp key shown ex due, rfl, rfl, rfl⟩⟩⟩
  · obtain ⟨y, e1, e2⟩ := fixed_eval (G := G) (slot := slot) (g := g) o k.2 x
    refine .of_eq ((fixed_seq e1 _).trans ((fixed_seq (fixed_map (G.fixed_look ..) _) _).trans
      (fixed_map (hk ▸ fixed_verify h _ x e2) _))) (by simp)
  · exact .bind (G.compute_calls ..) fun _ => .ite (.map (o ..).2) (.pure ..)
end Vrf.Hash.Graph
