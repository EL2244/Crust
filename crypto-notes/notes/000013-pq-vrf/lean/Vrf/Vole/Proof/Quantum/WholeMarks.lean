import Vrf.Vole.Proof.Quantum.WholePaths
import Vrf.Vole.Proof.Quantum.MarkTools
/-! # The commitments of one tree

No five seeds of a node give the same commitments below it, but for few tables. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function
open Finset hiding pi
open scoped ENNReal
namespace Tr
variable {Z P ι Seed Com : Type} {V : Z → Type}
/-- The commitments below a node with the seed s, from left to right. -/
def coms (X : P → Seed → Seed × Seed) (c : ι → Seed → Com) : Tr P ι → Seed → List Com
  | leaf x, s => [c x s]
  | node p l r, s => l.coms X c (X p s).1 ++ r.coms X c (X p s).2
theorem length_coms (X : P → Seed → Seed × Seed) (c : ι → Seed → Com) (t : Tr P ι) (s) : (t.coms X c s).length = t.leaves.length := by
  induction t generalizing s with
  | leaf x => rfl
  | node p l r hl hr => simp [coms, leaves, hl, hr]
theorem coms_congr {X X' : P → Seed → Seed × Seed} (c : ι → Seed → Com) (t : Tr P ι) (h : ∀ p ∈ t.nodes, X p = X' p) :
    t.coms X c = t.coms X' c := by
  induction t with
  | leaf x => rfl
  | node p l r hl hr =>
    funext s
    rw [coms, coms, h p (by simp [nodes]), hl fun p m => h p (by simp [nodes, m]), hr fun p m => h p (by simp [nodes, m])]
theorem val_grow_coms (g : (z : Z) → V z) (X : P → Seed → Prog Z V (Seed × Seed)) (c : ι → Seed → Com) (t : Tr P ι) (s) :
    (val g (t.grow X s)).map Prod.fst = t.leaves ∧
      (val g (t.grow X s)).map (fun y => c y.1 y.2) = t.coms (fun p s => val g (X p s)) c s := by
  induction t generalizing s with
  | leaf x => exact ⟨rfl, rfl⟩
  | node p l r hl hr => simp [grow, leaves, coms, hl, hr]
theorem nodes_succ (t : Tr P ι) : t.nodes.length + 1 = t.leaves.length := by
  induction t with
  | leaf x => rfl
  | node p l r hl hr => simp only [nodes, leaves, List.length_cons, List.length_append]; omega
/-- Two uniform seeds. -/
theorem pair_le [Fintype Seed] [Nonempty Seed] {X : P → Seed → Seed × Seed} {c : ι → Seed → Com} {l r : Tr P ι}
    (hl : Fib (l.coms X c) 4) (hr : Fib (r.coms X c) 4) (k) :
    mean (unif (Seed × Seed)) (fun v => ind (l.coms X c v.1 ++ r.coms X c v.2 = k)) ≤ .ofReal (16 / Fintype.card Seed ^ 2) := by
  refine (mean_unif_card (k := 16) (s := ({a | l.coms X c a = k.take l.leaves.length} : Finset Seed) ×ˢ
    ({a | r.coms X c a = k.drop l.leaves.length} : Finset Seed)) (fun v e => ?_) ?_).trans_eq (by simp [sq])
  · simp [← e, ← length_coms X c l v.1]
  · rw [card_product]; exact Nat.mul_le_mul (hl.le _) (hr.le _)
end Tr
theorem lookup_of_keys {ι β : Type} [BEq ι] [LawfulBEq ι] {l : List (ι × β)} (n : (l.map Prod.fst).Nodup) {y : ι × β} (m : y ∈ l) :
    l.lookup y.1 = some y.2 := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    obtain ⟨k, b⟩ := x
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · have : (y.1 == k) = false := beq_eq_false_iff_ne.2 fun e => n.1 (List.mem_map.2 ⟨y, m, e⟩)
      rw [List.lookup_cons, this]; exact ih n.2 m

namespace Whole
variable {F : Whole} (g : Tab (S := F.S) F.X F.R) (σ : F.z.Salt)
def below (t : Tr F.P F.Leaf) : F.Seed → List F.Com :=
  t.coms (fun p s => g (.node σ p s)) fun x s => (g (.leaf σ x.1 x.2 s)).1
theorem below_update {t : Tr F.P F.Leaf} {p} (h : p ∉ t.nodes) (s v) : below (update g (.node σ p s) v) σ t = below g σ t := by
  have (x : F.Leaf) (a) : update g (.node σ p s) v (.leaf σ x.1 x.2 a) = g (.leaf σ x.1 x.2 a) := update_of_ne (fun e => by cases e) ..
  simp only [below, this]
  exact Tr.coms_congr _ _ fun p' m => funext fun a => update_of_ne (fun e => h (by cases e; exact m)) ..
theorem below_node (p l r a) :
    below g σ (.node p l r) a = below g σ l (g (.node σ p a)).1 ++ below g σ r (g (.node σ p a)).2 := rfl
theorem rare_below [Fintype F.Pts] (t : Tr F.P F.Leaf) (n : t.nodes.Nodup) :
    mean (pi Pt.law) (fun g : Tab (S := F.S) F.X F.R => ind (¬ Fib (below g σ t) 4)) ≤ (Fintype.card F.Seed).choose 5 *
      (t.leaves.length * ENNReal.ofReal (1 / Fintype.card F.Com) ^ 4 +
        t.nodes.length * ENNReal.ofReal (16 / Fintype.card F.Seed ^ 2) ^ 4) := by
  induction t with
  | leaf x =>
    refine le_trans (le_trans (mean_ind_mono _ fun g _ h f => h (.of_comp List.headI f))
      (leaf_rare (S := F.S) (R := F.R) (X := F.X) σ x.1 x.2 4)) (le_of_eq ?_)
    simp [Tr.leaves, Tr.nodes]
  | node p l r hl hr =>
    rw [Tr.nodes, List.cons_append, List.nodup_cons, List.mem_append, not_or] at n
    have top := fib_rare (ρ := .ofReal (16 / Fintype.card F.Seed ^ 2)) Pt.law (fun s => (.node σ p s : F.Pts))
      (fun g => below g σ (.node p l r)) (fun g => Fib (below g σ l) 4 ∧ Fib (below g σ r) 4)
      (fun g a v h => by rwa [below_update g σ n.1.1, below_update g σ n.1.2] at h) (fun g a b v e => by
        rw [below_node, below_update g σ n.1.1, below_update g σ n.1.2, update_of_ne fun e' => e (by injection e')]; rfl)
      (fun g a y h => by
        refine le_trans (mean_ind_mono _ fun v _ e => ?_) (Tr.pair_le h.1 h.2 y)
        rwa [below_node, below_update g σ n.1.1, below_update g σ n.1.2, update_self] at e) 4
    refine (mean_ind_mono _ (E' := fun g => (¬ Fib (below g σ l) 4 ∨ ¬ Fib (below g σ r) 4) ∨
      (Fib (below g σ l) 4 ∧ Fib (below g σ r) 4) ∧ ¬ Fib (below g σ (.node p l r)) 4) fun g _ h => by tauto).trans
      ((mean_ind_or_le ..).trans ((add_le_add ((mean_ind_or_le ..).trans
        (add_le_add (hl n.2.of_append_left) (hr n.2.of_append_right))) top).trans_eq ?_))
    simp only [Tr.leaves, Tr.nodes, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
theorem classes_rare [Fintype F.Pts] : mean (pi Pt.law) (fun g : Tab (S := F.S) F.X F.R =>
    ind (¬ ∀ σ, Fib (below g σ F.tree.1) 4 ∧ Fib (below g σ F.tree.2) 4)) ≤ .ofReal F.classes := by
  refine (mean_ind_mono _ (E' := fun g => ∃ σ, ¬ Fib (below g σ F.tree.1) 4 ∨ ¬ Fib (below g σ F.tree.2) 4)
    fun g _ n => by simpa only [not_and_or, not_forall] using n).trans ((mean_some_le _ fun σ => (mean_ind_or_le ..).trans
      (add_le_add (rare_below σ _ F.formed.2.2.of_append_left) (rare_below σ _ F.formed.2.2.of_append_right))).trans ?_)
  have le (t : Tr F.P F.Leaf) : (t.nodes.length : ℝ≥0∞) ≤ t.leaves.length := by exact_mod_cast (Nat.le_succ _).trans_eq t.nodes_succ
  rw [classes, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ← one_div_pow, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    List.length_append, Nat.cast_add]
  grw [le, le]
  exact le_of_eq (by ring)
end Whole

def Whole.marks (F : Whole) [Fintype F.Pts] : Marks F.trees (16 / Fintype.card F.Seed ^ 2) F.classes := {
  M := List F.Com
  mark c := (F.tree.1.leaves ++ F.tree.2.leaves).map fun x => c x.1 x.2
  key σ a g := Whole.below g σ F.tree.1 a.1 ++ Whole.below g σ F.tree.2 a.2
  good g := ∀ σ, Fib (Whole.below g σ F.tree.1) 4 ∧ Fib (Whole.below g σ F.tree.2) 4
  eq σ a δ g := by
    let X (p : F.P) (s : F.Seed) := at' (S := F.S) (R := F.R) (X := F.X) (.node σ p s)
    let c (x : F.Leaf) (s : F.Seed) : F.Com := (g (.leaf σ x.1 x.2 s)).1
    have h₁ := Tr.val_grow_coms g X c F.tree.1 a.1
    have h₂ := Tr.val_grow_coms g X c F.tree.2 a.2
    have e : val g (F.trees.grow σ a δ) = fun i j =>
        ((val g (F.tree.1.grow X a.1) ++ val g (F.tree.2.grow X a.2)).lookup ⟨i, j⟩).getD default :=
      (val_bind ..).trans ((val_bind ..).trans rfl)
    have n := F.formed.1
    rw [← h₁.1, ← h₂.1, ← List.map_append] at n
    rw [e, ← h₁.1, ← h₂.1, ← List.map_append, List.map_map]
    refine .trans (List.map_congr_left fun y m => ?_) ((List.map_append ..).trans (congrArg₂ _ h₁.2 h₂.2))
    exact congrArg (fun s => c y.1 (s.getD default)) (lookup_of_keys n m)
  near σ a g g' e := by
    have h₁ : (fun p s => g (.node σ p s)) = fun p s => g' (.node σ p s) := funext₂ fun _ _ => e _ rfl
    have h₂ : (fun (x : F.Leaf) s => (g (.leaf σ x.1 x.2 s)).1) = fun x s => (g' (.leaf σ x.1 x.2 s)).1 :=
      funext₂ fun _ _ => congrArg Prod.fst (e _ rfl)
    have this (t) : Whole.below g σ t = Whole.below g' σ t := congrArg₂ (Tr.coms · · t) h₁ h₂
    rw [this, this]
  spread g σ k good := Tr.pair_le (good σ).1 (good σ).2 k
  rare := Whole.classes_rare }
theorem wholeMarks : WholeMarks := fun F _ => ⟨F.marks⟩
end Vrf.Vole
