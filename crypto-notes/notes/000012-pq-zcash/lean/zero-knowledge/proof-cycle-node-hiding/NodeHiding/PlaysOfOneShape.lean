import NodeHiding.SpliceDefinitions
/-! three plays of one shape -/
open Classical
noncomputable section
namespace NodeHiding
open PrunedLedger Hide KeyedHops
variable {N Z : ℕ} {b : Bool} {H : Hash ℕ}

theorem wt_nn {τ ν} (g : G1 τ ν) : 0 ≤ g.wt N (good b) := by
  induction g with
  | ret a => simp only [G1.wt, good]; split <;> norm_num
  | val x s k ih => exact avg_nn' fun v => by split; exacts [le_rfl, ih v]
  | neq x y k ih => exact ih
  | _ => exact le_rfl

variable (N Z b) in
def R1 (t : Fin 3 → T1) : Prop := ∀ X, ((t 0).named Z X).wt N (good b)
  ≤ ((t 1).named Z X).wt N (good b) + ((t 2).named Z X).wt N (good true)
theorem r_const (t : T1) : R1 N Z b fun _ => t := fun X => le_add_of_nonneg_right (wt_nn _)
theorem r_neq0 (x y) {k : Fin 3 → T1} (h : R1 N Z b k) : R1 N Z b fun i => .neq x y (k i) := fun X => by
  simp only [T1.named]; split; exacts [h _, r_const (Z := Z) .stop X]
theorem r_val0 (x s) {k : Fin 3 → ℕ → T1} (h : ∀ v, R1 N Z b (k · v)) : R1 N Z b fun i => .val x s (k i) := fun X => by
  simp only [T1.named]; split; swap; exact r_const (Z := Z) .stop X
  simp only [G1.wt, ← avg_add]
  exact avg_mono fun v _ => by split; exacts [by norm_num, h v _]
class Cl (Rl : (Fin 3 → T1) → Prop) : Prop where
  pre : ∀ p, Rl fun _ => .pre p
  stop : Rl fun _ => .stop
  neq : ∀ x y {k : Fin 3 → T1}, Rl k → Rl fun i => .neq x y (k i)
  val : ∀ x s {k : Fin 3 → ℕ → T1}, (∀ v, Rl (k · v)) → Rl fun i => .val x s (k i)
instance : Cl (R1 N Z b) := ⟨fun _ => r_const _, r_const _, r_neq0, r_val0⟩
variable (N Z) in
def R0 (t : Fin 3 → T1) : Prop := ∀ X, ((t 0).named Z X).wt N (good true) = 0
instance : Cl (R0 N Z) := ⟨fun _ _ => rfl, fun _ => rfl, fun x y k h X => by
    simp only [T1.named]; split; exacts [h _, rfl],
  fun x s k h X => by
    simp only [T1.named]; split; swap; rfl
    exact (avg_congr (g := fun _ => 0) fun v _ => by split; exacts [rfl, h v _]).trans (by simp [avg])⟩
variable {Rl : (Fin 3 → T1) → Prop} [Cl Rl]
theorem r_ite (c : Prop) [Decidable c] {k k' : Fin 3 → T1} (h : Rl k) (h' : Rl k') :
    Rl fun i => if c then k i else k' i := by
  by_cases e : c <;> simp only [e, if_true, if_false] <;> assumption
theorem r_look (σ p) {k : Fin 3 → ℕ → St Tag → T1} (h : ∀ v σ, Rl (k · v σ)) :
    Rl fun i => look1 H σ p (k i) := r_ite _ (Cl.pre _) (h _ _)
theorem r_node (c σ) {k : Fin 3 → Ref → St Tag → T1} (h : ∀ v σ, Rl (k · v σ)) :
    Rl fun i => node1 H c σ (k i) := by
  unfold node1
  cases c.plain with
  | some p => exact r_look _ _ (k := fun i v σ => k i (.w v) σ) fun v σ => h _ _
  | none =>
    simp only []
    cases List.lookup c (σ.see (c.args.filterMap Ref.word)).tab <;> exact h _ _
mutual
theorem r_ev : ∀ (x : T) (σ : St Tag) (k : Fin 3 → Ref → St Tag → T1), (∀ v σ, Rl (k · v σ)) →
    Rl fun i => ev1 H x σ (k i)
  | .w _, _, _, h => h _ _
  | .atom _, _, _, h => r_node (H := H) (.atom _) _ h
  | .h t a, σ, k, h => r_evs a σ (fun i rs σ => node1 H (.call t rs) σ (k i)) fun _ _ => r_node _ _ h
theorem r_evs : ∀ (a : List T) (σ : St Tag) (k : Fin 3 → List Ref → St Tag → T1), (∀ v σ, Rl (k · v σ)) →
    Rl fun i => evs1 H a σ (k i)
  | [], _, _, h => h _ _
  | x :: a, σ, k, h => r_ev x σ (fun i r σ => evs1 H a σ fun rs σ => k i (r :: rs) σ) fun r σ =>
      r_evs a σ (fun i rs σ => k i (r :: rs) σ) fun _ _ => h _ _
end
theorem r_settle {k : Fin 3 → St Tag → T1} (h : ∀ σ, Rl (k · σ)) :
    ∀ n (σ : St Tag), Rl fun i => settle1 H n σ (k i)
  | 0, σ => r_ite _ (h σ) Cl.stop
  | n + 1, σ => by
    unfold settle1
    rcases pick σ.tab with _ | ⟨p, r, l⟩
    · exact r_ite _ (h σ) Cl.stop
    · cases r with
      | w v => exact Cl.stop
      | s j => exact r_ite _ Cl.stop (r_settle h n _)
theorem r_cmp (u u') {k : Fin 3 → T1} (h : Rl k) : Rl fun i => cmp1 u u' (k i) :=
  r_ite _ (Cl.neq _ _ h) (r_ite _ (Cl.neq _ _ h) h)
theorem r_ties (x D) {k : Fin 3 → List T → T1} (h : ∀ D, Rl (k · D)) : Rl fun i => ties1 x D (k i) := by
  unfold ties1
  cases watch x with
  | none => exact h _
  | some u =>
    refine r_ite _ (h _) ?_
    generalize u :: D = D'
    induction D with
    | nil => exact h _
    | cons a D ih => exact r_cmp _ _ ih

variable (H Rl) in
def R2 (p : Fin 3 → Play Tag) : Prop := ∀ σ L D, Rl fun i => gameOne H (p i) σ L D
variable (H Rl) in
def Par {α} (m : M α) : Prop := ∀ k : Fin 3 → α → Play Tag, (∀ a, R2 H Rl (k · a)) → R2 H Rl fun i => m (k i)
theorem p_pure {α} (a : α) : Par H Rl (pure a : M α) := fun _ h => h a
theorem p_bind {α β} {m : M α} {f : α → M β} (h : Par H Rl m) (h' : ∀ a, Par H Rl (f a)) :
    Par H Rl (m >>= f) := fun k g => h (fun i a => f a (k i)) fun a => h' a k g
theorem p_each {α β} {f : α → M β} (h : ∀ a, Par H Rl (f a)) : ∀ l, Par H Rl (each f l)
  | [] => p_pure _
  | a :: l => p_bind (h a) fun _ => p_bind (p_each h l) fun _ => p_pure _
theorem p_ask (t a) : Par H Rl (Play.ask t a : M ℕ) := fun k h σ L D => by
  simp only [gameOne]
  exact r_look _ _ (k := fun i v σ => gameOne H (k i v) σ L D) fun v σ => h v σ L D
theorem p_shw (x) : Par H Rl (shw x) ∧ Par H Rl (PrunedLedger.dec x) := by
  constructor <;> intro k h σ L D <;> simp only [shw, PrunedLedger.dec, gameOne] <;> refine r_ev x σ _ fun r σ => ?_
  all_goals cases r with
    | w v => exact h v σ L D
    | s j => exact r_ties _ _ fun D => Cl.val _ _ fun v => r_settle (fun σ => h v σ _ _) _ _
theorem p_eq (x y) : Par H Rl (eqT x y) := fun k h σ L D => by
  simp only [eqT, gameOne]
  exact r_ev x σ _ fun r σ => r_ev y σ _ fun r' σ => r_ite _ (h _ _ _ _)
    (r_ties _ _ fun D => r_ties _ _ fun D => r_cmp _ _ (h _ _ _ _))
theorem p_mem (x l) : Par H Rl (memT x l) := p_bind (p_each (p_eq x) l) fun _ => p_pure _
theorem p_all (D) : Par H Rl (askAll D) := p_bind (p_each (fun _ => p_ask _ _) D) fun _ => p_pure _
theorem p_nodup : ∀ l, Par H Rl (nodupT l)
  | [] => p_pure _
  | x :: l => p_bind (p_mem x l) fun _ => p_bind (p_nodup l) fun _ => p_pure _

macro "par" : tactic => `(tactic| repeat' first
  | with_reducible exact p_pure _ | with_reducible exact p_eq _ _ | with_reducible exact p_mem _ _
  | with_reducible exact (p_shw _).1 | with_reducible exact (p_shw _).2 | with_reducible exact p_nodup _
  | with_reducible refine p_each (fun _ => ?_) _ | with_reducible refine p_bind ?_ fun _ => ?_ | split)

variable {U : ℕ} (P : Params) (S : Scheme ℕ)
theorem p_move0 (rs) (h : Hon U T) (B m) : Par H Rl (moveT P S rs h B m) := by
  simp only [moveT, acceptT, okT, proveT]; par
  simp only [evidT]; par
theorem p_move (rs) (h : Hon U T) (B m) : Par H Rl (moveT' P S rs h B m) := by
  unfold moveT'; split
  · exact p_bind (p_shw _).2 fun _ => p_move0 P S rs h B _
  · simp only [acceptT']; par
  · split
    · exact p_pure _
    · refine p_bind ?_ fun _ => ?_
      · simp only [proveT', acceptT', evidT']; par
      · simp only [relT]; par
  · exact p_move0 P S rs h B _
end NodeHiding
