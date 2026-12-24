import Vrf.Transparency.Proof.Hidden.Once
import Vrf.Transparency.Main.Counts
import Vrf.Transparency.Statement.HiddenCounts
/-! # The calls of the server, and of the programs that run it -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Function Labelling
namespace Costs
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {w v : Q → ℕ} {w' : Q' → ℕ} {n k : ℕ}
theorem mapM {f : α → Prog Q R β} (l : List α) (h : ∀ a, Costs w (f a) n) : Costs w (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((h a).bind fun _ => ih.bind (m := 0) fun _ => .pure _).le (by simp [add_mul, add_comm])
theorem each : ∀ (m : ℕ) {f : Fin m → Prog Q R β}, (∀ a, Costs w (f a) n) → Costs w (each m f) (m * n)
  | 0, _, _ => trivial
  | m + 1, f, h => by
    rw [each_succ]
    exact ((h 0).bind fun _ => (each m fun i => h i.succ).map _).le (by simp [add_mul, add_comm])
/-- A host with a store `μ` in its state, and an invariant that reads a second budget. -/
theorem serve_store {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : ℕ → σ → Prop} {μ : σ → ℕ} {p : Prog Q R α}
    (step : ∀ x s k, v x ≤ k → Inv k s → ∃ c d, Costs w' (h x s) c ∧ Leaves (fun r => Inv (k - v x) r.2 ∧ μ r.2 ≤ d) (h x s) ∧
      c + d ≤ w x + μ s) (hp : Costs w p n) (hk : Costs v p k) {s : σ} (i : Inv k s) : Costs w' (p.serve h s) (n + μ s) := by
  induction p generalizing n k s with
  | ret a => trivial
  | draw l' f ih => exact fun b hb => ih b (hp b hb) (hk b hb) i
  | ask x f ih =>
    obtain ⟨c, d, hc, l, e⟩ := step x s k hk.1 i
    exact (hc.bind_leaves l fun r a => (ih r.1 (hp.2 _) (hk.2 _) a.1).le (Nat.add_le_add_left a.2 _)).le (by have := hp.1; omega)
end Costs

section Backs
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {Γ : System rel V P K} {g np nv ns n k : ℕ}
def begunOk : Back ((G ⊕ X) ⊕ Z) X S N → List (Fin N × Bool) → Prop | .label j l _, m => (j, l) ∈ m | _, _ => True
def begunNext : Back ((G ⊕ X) ⊕ Z) X S N → List (Fin N × Bool) → List (Fin N × Bool) | .pub j l, m => (j, l) :: m | _, m => m
/-- Labels are asked only of generations that have begun. -/
def begun : Order (Back.Reply (X := X) (N := N) (S := S) (Hashes R X U V) Y Key Pub P) (List (Fin N × Bool)) :=
  ⟨begunOk, fun q m _ => begunNext q m⟩
variable (law : Γ.Lawful g np nv ns) {o : Tell (G ⊕ X) X → ℕ} {a : ℕ}
  (hk : ∀ j, Costs (fun x => o (.pass (.inl x))) (L.keygen j) k ∧ Costs (fun x => o (.pass (.inl x))) (L.fake j) k)
include law hk
theorem trial_begun (two t) {F : Front R X U Y Key Pub V P S N Prop} (h : Costs (backWeight o a (a * max np ns) k 0) F n)
    (ho : begun.Keeps (fun _ _ => True) F []) : Costs (tellWeight o a) (L.trial Γ two t F) n := by
  refine trial_costs L law two t (Costs.serve_keeps (μ := fun _ => 0) (Inv := fun m s => ∀ j l, (j, l) ∈ m →
    (source two t j l = .real → (s.keys j).isSome) ∧ (source two t j l = .ideal → (s.fakes j).isSome)) (fun c m s ok i => ⟨?_, _, 0,
      back_costs L law two t (b := a * ns) (κ := k) (κ' := 0) c s (fun j l e => ?_) (fun j l x e => ?_), fun _ => le_rfl, ?_⟩) h ho nofun)
  · rcases c with (((c | c) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [back]
    case key => exact i
    case label =>
      split
      · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ _ => i
      · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => i
      · exact Hop.leaves_map _ fun _ => i
    case pub =>
      split <;> rename_i e <;> refine Hop.leaves_bind (P := fun r : Pub × Held X Y Key Pub N => ∀ j' l', (j', l') ∈ (j, l) :: m →
        (source two t j' l' = .real → (r.2.keys j').isSome) ∧ (source two t j' l' = .ideal → (r.2.fakes j').isSome))
        (Hop.leaves_map _ fun _ j' l' e' => ?_) (fun r h => leaves_pure.2 (by split <;> split <;> exact h)) <;>
        rcases List.mem_cons.1 e' with e₂ | e₂ <;>
        first | (cases e₂; simp [e]; done) | (have := i _ _ e₂; by_cases d : j' = j <;> simp_all)
    all_goals exact Hop.leaves_map _ fun _ => i
  · constructor
    · cases s.keys j; exacts [(hk j).1, trivial]
    · cases s.fakes j; exacts [(hk j).2, trivial]
  · subst e
    refine (i _ _ ok).imp (fun h e => ?_) fun h e => ?_ <;> obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (h e) <;> rw [h] <;> trivial
  · rw [max_eq_left (Nat.mul_le_mul_left _ (le_max_right ..))]
theorem allIdeal_begun {F : Front R X U Y Key Pub V P S N α} (h : Costs (backWeight o a (a * max np ns) k 0) F n)
    (ho : begun.Keeps (fun _ _ => True) F []) : Costs (Sum.elim (fun x => o (.pass x)) fun _ => a) (L.allIdeal Γ F) n := by
  have pl {β m} {p : World (Pubs R X U) V β} (h : Costs (Sum.elim (fun x => o (.pass x)) fun _ => a) p m) :
      Costs (tryWeight (fun x => o (.pass x)) a (a * ns) (a * nv)) (System.plain p : Trier _ V S (Key × Key) P K β) m :=
    h.via fun x => by cases x <;> exact .call le_rfl
  have ll {β m} {p : Prog G R β} (h : Costs (fun x => o (.pass (.inl x))) p m) :
      Costs (Sum.elim (fun x => o (.pass x)) fun _ => a) (left (left p) : World (Pubs R X U) V β) m :=
    (h.via (w' := fun x => o (.pass x)) fun _ => .call le_rfl).via fun _ => .call le_rfl
  refine .map _ (ideal_costs law false (Costs.serve_keeps (μ := fun _ => 0) (Inv := fun m s => ∀ j l, (j, l) ∈ m →
    if l then (s.fakes j).isSome else (s.keys j).isSome) (fun c m s ok i => ⟨?_, _, 0, ?_, fun _ => le_rfl, le_rfl⟩) h ho nofun))
  · rcases c with (c | ⟨j, _ | _⟩ | ⟨j, _ | _, x⟩ | j | ⟨σ, j, j', _ | _⟩) <;> simp only [lateBack]
    case key => exact i
    case label.false => exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ _ => i
    case label.true => exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => i
    case' pub.false | pub.true =>
      refine Hop.leaves_map _ fun _ j' l' e' => ?_
      rcases List.mem_cons.1 e' with e₂ | e₂
      · cases e₂; simp
      · have := i _ _ e₂; cases l' <;> by_cases d : j' = j <;> simp_all
    all_goals exact Hop.leaves_map _ fun _ => i
  · rcases c with ((c | z) | ⟨j, _ | _⟩ | ⟨j, _ | _, x⟩ | j | ⟨σ, j, j', _ | _⟩) <;> simp only [lateBack, backWeight]
    · exact .map _ (pl (.call le_rfl))
    · exact .map _ (pl (.call le_rfl))
    · refine .map _ (pl (ll (.le ?_ (le_max_left ..)))); cases s.keys j; exacts [(hk j).1, trivial]
    · refine .map _ (pl (ll (.le ?_ (le_max_left ..)))); cases s.fakes j; exacts [(hk j).2, trivial]
    · obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (i _ _ ok)
      rw [h]; exact (pl (ll (m := 0) (.pure _))).bind fun _ => Costs.bind (m := 0) (.call (le_max_right ..)) fun _ => trivial
    · obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 (i _ _ ok)
      rw [h]; refine (pl (ll (m := 0) (.pure _))).bind fun _ => .map _ ?_
      unfold Labelling.draw; split
      · trivial
      · exact fun _ _ => trivial
    · trivial
    · refine .map _ ?_; split
      · exact pl (.le ((Costs.of_calls a (law.prove _ _)).via fun _ => .call le_rfl) (Nat.mul_le_mul_left _ (le_max_left ..)))
      · trivial
    · exact .map _ (.call (Nat.mul_le_mul_left _ (le_max_right ..)))
end Backs
end Vrf.Transparency
