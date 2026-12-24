import Vrf.Hash.Delay.Proof.Base
/-! # The values of the real game -/
noncomputable section
namespace Vrf.Hash.Delay.Family
open Classical Common Quantum.Textbook Function
open scoped ENNReal
variable {X ι κ Y α : Type} (F : Family X ι κ Y)

/-- No name stands twice, and a point reads neither its own name nor a later one. -/
def Topo : List ι → Prop
  | [] => True
  | i :: l => i ∉ l ∧ (∀ j ∈ i :: l, ∀ v y, F.point (.inl i) (update v j y) = F.point (.inl i) v) ∧ Topo l
def fold (l : List ι) (s : ι → Y) : Program X Y (ι → Y) := l.foldlM (fun v i => update v i <$> call (F.point (.inl i) v)) s
theorem fold_cons (i l s) : F.fold (i :: l) s = .ask (F.point (.inl i) s) fun y => F.fold l (update s i y) := rfl
def foldAt (g : X → Y) (l : List ι) (s : ι → Y) : ι → Y := l.foldl (fun v i => update v i (g (F.point (.inl i) v))) s
theorem fixed_fold (g : X → Y) (l s) : fixed g (F.fold l s) = .pure (F.foldAt g l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact ih _
theorem foldAt_off (g : X → Y) {l : List ι} {i} (h : i ∉ l) (s) : F.foldAt g l s i = s i := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih => exact (ih (fun a => h (.tail _ a)) _).trans (update_of_ne (fun a : i = j => h (a ▸ .head _)) ..)
theorem foldAt_keeps (g : X → Y) {β} {f : (ι → Y) → β} {l : List ι} (h : ∀ j ∈ l, ∀ v y, f (update v j y) = f v) (s) :
    f (F.foldAt g l s) = f s := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih => exact (ih (fun a b => h a (.tail _ b)) _).trans (h j (.head _) ..)
theorem foldAt_on (g : X → Y) {l : List ι} (t : F.Topo l) {i} (h : i ∈ l) (s) :
    F.foldAt g l s i = g (F.point (.inl i) (F.foldAt g l s)) := by
  induction l generalizing s with
  | nil => cases h
  | cons j l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rw [F.foldAt_keeps g t.2.1 s]; exact (F.foldAt_off g t.1 _).trans (update_self ..)
    · exact ih t.2.2 h _

/-- The table after the points of l are written, and the condition that each was new. -/
def put (w : ι → Y) : List ι → (X → Option Y) → X → Option Y
  | [], T => T
  | i :: l, T => put w l (update T (F.point (.inl i) w) (some (w i)))
def New (w : ι → Y) : List ι → (X → Option Y) → Prop
  | [], _ => True
  | i :: l, T => T (F.point (.inl i) w) = none ∧ New w l (update T (F.point (.inl i) w) (some (w i)))
theorem put_off (w : ι → Y) {l : List ι} {x} (h : ∀ i ∈ l, F.point (.inl i) w ≠ x) (T) : F.put w l T x = T x := by
  induction l generalizing T with
  | nil => rfl
  | cons i l ih => exact (ih (fun a b => h a (.tail _ b)) _).trans (update_of_ne (h i (.head _)).symm ..)
theorem put_on (w : ι → Y) {l : List ι} (inj : ∀ i ∈ l, ∀ j ∈ l, F.point (.inl i) w = F.point (.inl j) w → i = j) {i} (h : i ∈ l) (T) :
    F.put w l T (F.point (.inl i) w) = some (w i) := by
  induction l generalizing T with
  | nil => cases h
  | cons j l ih =>
    by_cases c : i ∈ l
    · exact ih (fun a b a' b' => inj a (.tail _ b) a' (.tail _ b')) c _
    · obtain rfl := (List.mem_cons.1 h).resolve_right c
      exact (F.put_off w (fun a b e => c (inj a (.tail _ b) i h e ▸ b)) _).trans (update_self ..)
theorem new_of (w : ι → Y) {l : List ι} (t : F.Topo l) (inj : ∀ i ∈ l, ∀ j ∈ l, F.point (.inl i) w = F.point (.inl j) w → i = j)
    {T} (h : ∀ i ∈ l, T (F.point (.inl i) w) = none) : F.New w l T := by
  induction l generalizing T with
  | nil => trivial
  | cons j l ih =>
    exact ⟨h j (.head _), ih t.2.2 (fun a b a' b' => inj a (.tail _ b) a' (.tail _ b')) fun i hi =>
      (update_of_ne (fun e => t.1 (inj i (.tail _ hi) j (.head _) e ▸ hi)) ..).trans (h i (.tail _ hi))⟩

variable [Fintype ι] [Fintype Y] [Nonempty Y]
/-- Values that are computed by new calls are uniform, and the table holds them. -/
theorem le_fold {l : List ι} (t : F.Topo l) (K : (ι → Y) × (X → Option Y) → ℝ≥0∞) (T : (ι → Y) → X → Option Y) (c : (ι → Y) → Prop)
    (hT : ∀ j ∈ l, ∀ v y, T (update v j y) = T v) (hc : ∀ j ∈ l, ∀ v y, c (update v j y) = c v) :
    mean (unif (ι → Y)) (fun w => Common.ind (c w ∧ F.New w l (T w)) * K (w, F.put w l (T w))) ≤
      mean (unif (ι → Y)) fun s => Common.ind (c s) * mean (lazyT (fun _ => unif Y) (F.fold l s) (T s)) K := by
  induction l generalizing T c with
  | nil => exact le_of_eq (mean_congr _ fun w _ => by simp [New, put, fold, lazyT_pure, mean_pure])
  | cons i l ih =>
    have := ih t.2.2 (fun w => update (T w) (F.point (.inl i) w) (some (w i))) (fun w => c w ∧ T w (F.point (.inl i) w) = none)
      (fun j hj v y => by
        simp only [hT j (.tail _ hj), t.2.1 j (.tail _ hj), update_of_ne (fun a : i = j => t.1 (a ▸ hj))])
      (fun j hj v y => by simp only [hT j (.tail _ hj), hc j (.tail _ hj), t.2.1 j (.tail _ hj)])
    refine le_trans (le_of_eq (mean_congr _ fun w _ => by simp only [New, put, and_assoc])) (this.trans ?_)
    rw [← mean_redraw i]
    refine mean_mono _ fun s _ => ?_
    simp only [hT i (.head _), hc i (.head _), t.2.1 i (.head _), update_self, mean_mul]
    by_cases a : c s ∧ T s (F.point (.inl i) s) = none
    · rw [ind_pos a, ind_pos a.1, fold_cons, lazyT_ask_none _ a.2, mean_bind]
    · rw [ind_neg a, zero_mul]; exact zero_le

def order : List ι := (Finset.univ.filter F.hashed).toList.mergeSort fun i j => F.rank i ≤ F.rank j
omit [Fintype Y] [Nonempty Y] in
theorem mem_order {i} : i ∈ F.order ↔ F.hashed i := by simp [order]
variable {F} {ε δ : ℝ}
theorem topo (ok : F.Ok ε δ) : F.Topo F.order := by
  have n : F.order.Nodup := (List.mergeSort_perm ..).nodup_iff.2 (Finset.nodup_toList _)
  have s : F.order.Pairwise fun i j => F.rank i ≤ F.rank j := by
    simpa [order] using List.pairwise_mergeSort (le := fun i j => decide (F.rank i ≤ F.rank j)) (fun a b c => by simpa using le_trans)
      (fun a b => by simpa using le_total _ _) (Finset.univ.filter F.hashed).toList
  have m : ∀ i ∈ F.order, F.hashed i := fun i => F.mem_order.1
  generalize F.order = l at n s m
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.nodup_cons] at n; rw [List.pairwise_cons] at s
    refine ⟨n.1, fun j hj v y => ok.reads _ _ _ fun k hk => update_of_ne (fun a => ?_) .., ih n.2 s.2 fun j hj => m j (.tail _ hj)⟩
    have := ok.below i (m i (.head _)) k hk
    rcases List.mem_cons.1 hj with rfl | hj
    · exact this.ne (congrArg _ a)
    · exact absurd (s.1 j hj) (by rw [← a]; omega)
theorem solves_foldAt (ok : F.Ok ε δ) (g : X → Y) (s) : F.Solves g s (F.foldAt g F.order s) := fun i => by
  split_ifs with h
  exacts [F.foldAt_on g (topo ok) (F.mem_order.2 h) s, F.foldAt_off g (fun a => h (F.mem_order.1 a)) s]
theorem solves_unique (ok : F.Ok ε δ) {g : X → Y} {s v v'} (h : F.Solves g s v) (h' : F.Solves g s v') : v = v' := by
  funext i
  induction hn : F.rank i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [h i, h' i]
    split_ifs with a
    · rw [ok.reads _ v v' fun j hj => ih _ (hn ▸ ok.below i a j hj) j rfl]
    · rfl
theorem fixed_values (ok : F.Ok ε δ) {g : X → Y} {s v} (h : F.Solves g s v) : fixed g (F.values s) = .pure v :=
  solves_unique ok h (solves_foldAt ok g s) ▸ F.fixed_fold g _ s
end Vrf.Hash.Delay.Family
namespace Vrf.Hash.Delay
open Classical Common Quantum.Textbook Function Family
theorem computes : Computes := fun _ _ _ _ _ _ _ _ _ _ ok g s =>
  ⟨⟨_, solves_foldAt ok g s, fun _ h => solves_unique ok h (solves_foldAt ok g s)⟩, fun _ => fixed_values ok⟩
theorem fixed_answer {X ι κ Y α : Type} (F : Family X ι κ Y) (g : X → Y) (v) (p : Program (Call X ι κ) Y α) (S) :
    (fixed g (p.serve (F.answer v) S)).map Prod.fst = fixed (F.table g v) p := by
  induction p generalizing S with
  | ret a => exact PMF.pure_map ..
  | draw p k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b S))
  | ask c k ih => cases c <;> exact ih _ _
theorem ties : Ties := fun _ _ _ _ _ _ _ F _ _ ok _ p p' sol hs h => by
  rw [Family.real, random, random, ← lazy_map]
  refine lazy_of_fixed _ fun g => ?_
  rw [h, Hop.fixed_map]
  refine Eq.trans ?_ (PMF.map_bind ..).symm
  refine congrArg _ (funext fun s => ?_)
  show _ = (fixed g (F.values s >>= _)).map _
  rw [Hop.fixed_bind, fixed_values ok (hs g s), PMF.pure_bind, Hop.fixed_map, PMF.map_comp, ← fixed_answer F g _ p ∅]; rfl
end Vrf.Hash.Delay
