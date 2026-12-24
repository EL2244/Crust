import Vrf.Hash.Graph.Proof.Trees
import Vrf.Hash.Graph.Proof.Schemes
/-! # The graph's values and verifier on a tree, against node and climb -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Finset HashGraph
variable {X : Type} {L h d : ℕ} {salted : Bool} {point : Site → List Node → X} {read : Site → Node → Node} {extra : Finset Site}
  {g : X → Node} {par : ℕ → ℕ → Node → Node → Node}

theorem lookup_idx {key : ℕ → Site} (k : Function.Injective key) (path : List Node) (v y) :
    (path.mapIdx fun l y => (key l, y)).lookup v = some y ↔ ∃ l, key l = v ∧ path[l]? = some y := by
  induction path generalizing key with
  | nil => simp
  | cons a path ih =>
    rw [List.mapIdx_cons, List.lookup_cons]
    by_cases e : v = key 0
    · subst e; simp [k.eq_iff]
    · rw [beq_false_of_ne e, ih fun _ _ e => Nat.succ_injective (k e)]
      exact ⟨fun ⟨l, q⟩ => ⟨l + 1, q⟩, fun ⟨l, q⟩ => by cases l; exacts [absurd q.1.symm e, ⟨_, q⟩]⟩
theorem pathView_link (c j x path) : pathView c j x path (.link c (j + 1)) = some x := by simp [pathView]
theorem pathView_some {c j x path v y} : pathView c j x path v = some y ↔
    v = .link c (j + 1) ∧ x = y ∨ ∃ l, level l ((c / 2 ^ l) ^^^ 1) = v ∧ path[l]? = some y := by
  by_cases e : v = .link c (j + 1)
  · subst e; simp [pathView_link, eq_comm (b := Site.link ..), link_level]
  · rw [pathView, List.lookup_cons, beq_false_of_ne e, lookup_idx fun _ _ e => (level_inj.1 e).1]; simp [e]

local notation "D" => dag L salted point read d
variable (hp : ∀ l i a b, (dag L salted point read d).hashAt g (.fork l i) [a, b] = par l i a b)
include hp
theorem val_level (s) (l i) : (D).val g s (level l i) = nodeI par (fun c => (D).val g s (.link c 0)) l i := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih => rw [level, Dag.val_eq, if_pos (by simp [dag]), nodeI_succ, ← ih, ← ih]; exact hp ..
theorem pathView_honest (s) {P} (p : Fin (P * 2 ^ h) × Fin L) : pathView p.1 p.2 ((D).val g s (.link p.1 (p.2 + 1)))
    (siblingsI par (fun c => (D).val g s (.link c 0)) h p.1) = view ((D).val g s) ((forest D extra P h L).proof p) := by
  funext v; ext y
  simp only [Option.mem_def, pathView_some, siblingsI_eq, view, View.only, Option.ite_none_right_eq_some, mem_proof, ← val_level hp]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨l, rfl, q⟩); · simp
    simp only [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at q
    obtain ⟨_, ⟨hl, rfl⟩, rfl⟩ := q
    exact ⟨.inr ⟨l, hl, rfl⟩, rfl⟩
  · rintro ⟨rfl | ⟨l, hl, rfl⟩, q⟩
    exacts [.inl ⟨rfl, Option.some.inj q⟩, .inr ⟨l, rfl, by simp [hl, ← q]⟩]

local notation "F" => forest (dag L salted point read d) extra 1 h L
variable (h1 : extra ⊆ {.salt}) (h2 : salted → .salt ∈ extra) (p : Fin (1 * 2 ^ h) × Fin L) (kv : View Site Node) (r x : Node)
  (path : List Node) (hl : path.length = h) (hk : ∀ v, v ≠ .salt → kv v = rootView h r v)
/-- What the verifier holds after its hashes. -/
abbrev filled (G : HashGraph Site Node (Fin (1 * 2 ^ h) × Fin L) fun _ : X => Node) (g : X → Node) : View Site Node :=
  G.fill g (G.sorted (G.redo p)) (kv.merge ((pathView p.1 p.2 x path).only (G.proof p)))
include h1 h2 hk
omit hp in
theorem filled_sent {v} (m : v ∈ (F).proof p) : filled p kv x path F g v = pathView p.1 p.2 x path v := by
  have : kv v = none := by
    rcases mem_proof.1 m with rfl | ⟨l, hl, rfl⟩
    · rw [hk _ (by simp), rootView, if_neg (by simp [link_level])]
    · rw [hk _ salt_level.symm, rootView, if_neg (by simp [level_inj]; omega)]
  rw [filled, Dag.filled_out _ _ _ _ (disjoint_left.1 (forest_valid h1 h2 p).2.1 m)]
  simp [View.merge, View.only, this, m]
include hl
theorem filled_root {y} (hy : filled p kv x path F g (.link p.1 0) = some y) :
    filled p kv x path F g (level h 0) = some (climbI par 0 p.1 y path) := by
  have (l) (le : l ≤ h) : ∃ z, filled p kv x path F g (level l (p.1 / 2 ^ l)) = some z ∧
      climbI par l (p.1 / 2 ^ l) z (path.drop l) = climbI par 0 p.1 y path := by
    induction l with
    | zero => exact ⟨y, by simpa [level] using hy, by simp⟩
    | succ l ih =>
      obtain ⟨z, e1, e2⟩ := ih (by omega)
      have e3 : filled p kv x path F g (level l ((p.1 / 2 ^ l) ^^^ 1)) = some path[l] := by
        rw [filled_sent h1 h2 p kv r x path hk (mem_proof.2 (.inr ⟨l, le, rfl⟩))]
        exact pathView_some.2 (.inr ⟨l, rfl, by simp⟩)
      rw [List.drop_eq_getElem_cons (by omega), climbI_cons, ← half] at e2
      refine ⟨_, (Dag.filled_in _ _ _ _ (path_redo p le)).trans ?_, e2⟩
      rw [xor_one] at e3
      show some ((D).hashAt g (.fork ..) ([level l (2 * _), level l (2 * _ + 1)].filterMap (filled p kv x path F g))) = _
      split_ifs at e3 ⊢ with c
      · rw [show 2 * (p.1.1 / 2 ^ (l + 1)) = p.1 / 2 ^ l by rw [half]; omega]; simp [e1, e3, hp]
      · rw [show 2 * (p.1.1 / 2 ^ (l + 1)) = p.1 / 2 ^ l - 1 by rw [half]; omega,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero fun z => c (by rw [z]))]; simp [e1, e3, hp]
  obtain ⟨z, e1, e2⟩ := this h le_rfl
  rw [Nat.div_eq_of_lt (by simpa using p.1.2), List.drop_of_length_le hl.le, climbI_nil] at *
  rw [e1, e2]
/-- The graph's verifier accepts if and only if the path climbs to the root. -/
theorem verify_forest {Out} (out : _ → View Site Node → Prog X (fun _ => Node) Out) {y o}
    (hy : filled p kv x path F g (.link p.1 0) = some y) (ho : ∀ w : View Site Node, w (level h 0) = some r →
      w (.link p.1 (p.2 + 1)) = some x → (∀ v ∈ extra, w v = kv v) → fixed g (out p w) = .pure o) :
    fixed g ((F).verify id out kv p (pathView p.1 p.2 x path)) = .pure (if climbI par 0 p.1 y path = r then some o else none) := by
  have e := filled_root hp h1 h2 p kv r x path hl hk hy
  have kr : kv (level h 0) = some r := (hk _ salt_level.symm).trans (if_pos rfl)
  have pr : level h 0 ∈ (F).pub := mem_pub.2 (.inl ⟨0, one_pos, rfl⟩)
  have sr : Site.salt ∉ (F).redo p := by simp [mem_redo]
  rw [HashGraph.verify, fixed_seq (Dag.fixed_compute ..)]
  by_cases c : climbI par 0 p.1 y path = r
  · rw [if_pos c, if_pos, fixed_map (ho _ ?_ ?_ fun v m => ?_)]
    · exact (if_pos (mem_union_left _ pr)).trans (c ▸ e)
    · exact (if_pos (mem_union_right _ (mem_singleton_self _))).trans
        ((filled_sent h1 h2 p kv r x path hk (mem_proof.2 (.inl rfl))).trans (pathView_link ..))
    · obtain rfl := mem_singleton.1 (h1 m)
      refine (if_pos (mem_union_left _ (mem_pub.2 (.inr m)))).trans ((Dag.filled_out _ _ _ _ sr).trans ?_)
      simp [View.merge, View.only, mem_proof, eq_comm (b := Site.salt), salt_level]
    · refine ⟨fun v m => ?_, fun v m => ?_⟩
      · rcases mem_proof.1 m with rfl | ⟨l, hl', rfl⟩
        · simp [pathView_link]
        · exact fun n => nomatch n.symm.trans (pathView_some.2 (.inr ⟨l, rfl, List.getElem?_eq_getElem (hl ▸ hl')⟩))
      · obtain ⟨i, hi, rfl⟩ := pub_level h1 (mem_inter.1 m).1 fun q => sr (q ▸ (mem_inter.1 m).2)
        obtain rfl : i = 0 := by omega
        exact e.trans (c ▸ kr.symm)
  · rw [if_neg c, if_neg]; · rfl
    intro ⟨_, q⟩
    have := q _ (mem_inter.2 ⟨pr, by simpa [Nat.div_eq_of_lt (show p.1.1 < 2 ^ h by simpa using p.1.2)] using path_redo p le_rfl⟩)
    exact c (Option.some.inj (e.symm.trans (this.trans kr)))
end Vrf.Hash.Graph
