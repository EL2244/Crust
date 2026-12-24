import Common.Tools.Calls
import Common.Tools.Law
import Vrf.Hash.Proof.Schemes
import Vrf.Hash.Graph.Statement.Model
/-! # Values of nodes under a fixed hash -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Function
variable {V Val Q α β : Type} {R : Q → Type} {g : (x : Q) → R x}

theorem fixed_seq {p : Prog Q R α} {a : α} (h : fixed g p = .pure a) (f : α → Prog Q R β) :
    fixed g (p >>= f) = fixed g (f a) := by rw [fixed_bind, h, PMF.pure_bind]
theorem fixed_pure (a : α) : fixed g (pure a : Prog Q R α) = .pure a := rfl
theorem fixed_map {p : Prog Q R α} {a : α} (h : fixed g p = .pure a) (f : α → β) : fixed g (f <$> p) = .pure (f a) :=
  fixed_seq h fun a => pure (f a)
theorem fixed_mapM (l : List α) (f : α → Prog Q R β) (f' : α → β) (h : ∀ a ∈ l, fixed g (f a) = .pure (f' a)) :
    fixed g (l.mapM f) = .pure (l.map f') := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, fixed_seq (h a (by simp)), fixed_seq (ih fun b hb => h b (by simp [hb]))]; rfl
theorem noDraw_fixed {p : Prog Q R α} (h : NoDraw p) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)

/-- w holds the values f on A. -/
def Has (w : View V Val) (f : V → Val) (A : Finset V) : Prop := ∀ v ∈ A, w v = some (f v)
/-- w holds no value but those of f. -/
def Sound (w : View V Val) (f : V → Val) : Prop := ∀ v y, w v = some y → y = f v
theorem has_view (f : V → Val) (A : Finset V) : Has (view f A) f A := fun _ h => if_pos h
theorem sound_view (f : V → Val) (A : Finset V) : Sound (view f A) f := fun v y h => by
  unfold view View.only at h; split_ifs at h; exact (Option.some.inj h).symm
theorem Has.mono {w : View V Val} {f A B} (h : Has w f B) (s : A ⊆ B) : Has w f A := fun v hv => h v (s hv)
theorem Has.only {w : View V Val} {f A} (h : Has w f A) : w.only A = view f A := funext fun v => by
  unfold view View.only; split_ifs with e; exacts [h v e, rfl]
theorem Sound.merge {w w' : View V Val} {f} (h : Sound w f) (h' : Sound w' f) : Sound (w.merge w') f := fun v y e => by
  unfold View.merge at e
  cases e' : w v with
  | none => rw [e'] at e; exact h' v y e
  | some z => rw [e'] at e; exact h v y (e'.trans e)
theorem Has.merge {w w' : View V Val} {f A B} (s : Sound w f) (h : Has w f A) (h' : Has w' f B) :
    Has (w.merge w') f (A ∪ B) := fun v hv => by
  unfold View.merge
  cases e' : w v with
  | none => rcases Finset.mem_union.1 hv with a | b; · simp [h v a] at e'
            · exact h' v b
  | some z => rw [s v z e']; rfl
theorem view_merge (f : V → Val) (A B : Finset V) : (view f A).merge (view f B) = view f (A ∪ B) := funext fun v => by
  by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> simp [view, View.only, View.merge, a, b]

namespace Dag
variable (D : Dag V Val R) (g) (s : V → Val)
def hashAt (v : V) (l : List Val) : Val := D.read v _ (g (D.point v l))
theorem fixed_hash (v l) : fixed g (D.hash v l) = .pure (D.hashAt g v l) := rfl
theorem val_eq (v) : D.val g s v = if D.hashed v then D.hashAt g v ((D.inputs v).map (D.val g s)) else s v := by
  rw [val, List.attach_map_val (f := D.val g s)]; rfl
theorem fixed_value (v) : fixed g (D.value s v) = .pure (D.val g s v) := by
  induction h : D.rank v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rw [value, val]; split_ifs; swap; · rfl
    exact (fixed_seq (fixed_mapM (D.inputs v).attach _ (fun u => D.val g s u.1)
      fun u _ => ih _ (h ▸ D.below v u.1 u.2) _ rfl) _).trans rfl
theorem fixed_look (A : Finset V) : fixed g (D.look s A) = .pure (view (D.val g s) A) := by
  have (l : List V) : fixed g (l.foldr (fun v w => do let y ← D.value s v; let w ← w; pure (update w v (some y)))
      (pure fun _ => none)) = .pure (view (D.val g s) l.toFinset) := by
    induction l with
    | nil => congr 1
    | cons a l ih =>
      rw [List.foldr_cons, fixed_seq (fixed_value ..), fixed_seq ih, fixed_pure]; congr 1; funext v
      by_cases e : v = a <;> simp [view, View.only, e]
  exact (this A.toList).trans (by rw [Finset.toList_toFinset])

def sorted (W : Finset V) : List V := W.toList.mergeSort fun a b => D.rank a ≤ D.rank b
def fill (l : List V) (w : View V Val) : View V Val :=
  l.foldl (fun w v => update w v (some (D.hashAt g v ((D.inputs v).filterMap w)))) w
theorem fixed_compute (W w) : fixed g (D.compute W w) = .pure (D.fill g (D.sorted W) w) := by
  unfold compute sorted fill; generalize W.toList.mergeSort _ = l
  induction l generalizing w with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons, fixed_seq (fixed_map (fixed_hash ..) _), ih]; rfl
theorem compute_calls (W w) : (D.compute W w).Calls (fun _ => true) W.card := by
  have : (W.toList.mergeSort fun a b => D.rank a ≤ D.rank b).length = W.card := by simp
  rw [← this]; unfold compute; generalize W.toList.mergeSort _ = l
  induction l generalizing w with
  | nil => trivial
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact Prog.Calls.bind_le (Prog.Calls.map (Prog.Calls.map (Prog.Calls.call_one _))) (fun _ => ih _) (by simp [add_comm])
theorem fill_out (l : List V) (w) {v} (h : v ∉ l) : D.fill g l w v = w v := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at h
    exact (ih _ h.2).trans (update_of_ne h.1 ..)
theorem fill_in (l : List V) (hl : l.Pairwise fun a b => D.rank a ≤ D.rank b) (w) {v} (h : v ∈ l) :
    D.fill g l w v = some (D.hashAt g v ((D.inputs v).filterMap (D.fill g l w))) := by
  induction l generalizing w with
  | nil => cases h
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases e : v ∈ l; · exact ih hl.2 _ e
    obtain rfl : v = a := by simpa [e] using h
    refine (D.fill_out g l _ e).trans ((update_self ..).trans ?_)
    congr 2; refine List.filterMap_congr fun u hu => (D.fill_out g _ w ?_).symm
    have := D.below v u hu
    rw [List.mem_cons, not_or]; exact ⟨fun e => by simp [e] at this, fun m => by have := hl.1 u m; omega⟩
theorem mem_sorted {W : Finset V} {v} : v ∈ D.sorted W ↔ v ∈ W := by simp [sorted]
theorem filled_out (W w) {v} (h : v ∉ W) : D.fill g (D.sorted W) w v = w v := D.fill_out g _ w (mt D.mem_sorted.1 h)
theorem filled_in (W w) {v} (h : v ∈ W) : D.fill g (D.sorted W) w v =
    some (D.hashAt g v ((D.inputs v).filterMap (D.fill g (D.sorted W) w))) := by
  refine D.fill_in g _ ?_ w (D.mem_sorted.2 h)
  have := List.pairwise_mergeSort (le := fun a b => decide (D.rank a ≤ D.rank b))
    (fun a b c => by simp; omega) (fun a b => by simp; omega) W.toList
  exact this.imp fun h => by simpa using h
theorem filterMap_has {w : View V Val} {f : V → Val} {l : List V} (h : ∀ u ∈ l, w u = some (f u)) :
    l.filterMap w = l.map f := by rw [List.filterMap_congr h]; exact List.filterMap_eq_map ▸ rfl
theorem filled_has {A W w} (hd : D.Derives A W) (h : Has w (D.val g s) A) :
    Has (D.fill g (D.sorted W) w) (D.val g s) (A ∪ W) := by
  intro v hv
  induction e : D.rank v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases m : v ∈ W
    · rw [D.filled_in g W w m, val_eq, if_pos (hd v m).1,
        filterMap_has fun u hu => ih _ (e ▸ D.below v u hu) u ((hd v m).2 u hu) rfl]
    · rw [D.filled_out g W w m]; exact h v (by simpa [m] using hv)
theorem compute_view {A W} (hd : D.Derives A W) :
    fixed g (D.compute W (view (D.val g s) A)) = .pure (view (D.val g s) (A ∪ W)) := by
  rw [fixed_compute, ← (D.filled_has g s hd (has_view _ A)).only]; congr 1; funext v
  unfold View.only; split_ifs with e; · rfl
  rw [Finset.mem_union, not_or] at e
  rw [D.filled_out g W _ e.2]; exact if_neg e.1
end Dag
end Vrf.Hash.Graph
