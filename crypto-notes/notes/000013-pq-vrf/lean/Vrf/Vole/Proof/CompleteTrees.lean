import Vrf.Vole.Statement.Complete
import Vrf.Vole.Proof.CompleteAlg
/-! # Both kinds of seed trees are correct -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z)

section LeanForm
variable {H : Type} (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)) (a δ : Bits H)
theorem val_split (n : ℕ) (skip : Option (Idx n)) (x : Idx n → Bits H) (j : Idx (n + 1)) : val g (split T n skip x) j =
    (if some (Fin.init j) = skip then 0 else val g (T n (Fin.init j) (x (Fin.init j)))) + j (Fin.last _) • x (Fin.init j) := by
  simp only [split, val_bind, val_all, val_pure, val_ite]
theorem sum_F2 {M : Type} [AddCommMonoid M] (f : F2 → M) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
theorem sum_growTree (n : ℕ) : ∑ j, val g (growTree T a δ n) j = δ := by
  induction n with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) F2).symm.sum_comp, sum_F2]
    simp [growTree, ← add_assoc, add_self2]
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (n + 2) => F2).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine .trans (sum_congr rfl fun p _ => ?_) ih
    simp [growTree, val_split, sum_F2, Fin.snocEquiv, ← add_assoc, add_self2]
theorem val_revealTree (n : ℕ) (j : Idx n) : (val g (revealTree T a δ n j)).2 = val g (growTree T a δ n) j := by
  induction n with
  | zero => rfl
  | succ n ih => simp [revealTree, growTree, val_split, ih]
theorem F2_ne {a b : F2} (h : a ≠ b) : a = b + 1 := by revert a b; decide
theorem val_regrowTree (n : ℕ) (hid j : Idx n) (h : j ≠ hid) :
    val g (regrowTree T n hid (val g (revealTree T a δ n hid)).1) j = val g (growTree T a δ n) j := by
  induction n with
  | zero =>
    have : j 0 = hid 0 + 1 := F2_ne fun e => h (funext fun i => by rw [Fin.fin_one_eq_zero i, e])
    simp [regrowTree, revealTree, growTree, h, this]
  | succ n ih =>
    simp only [regrowTree, revealTree, growTree, val_bind, val_pure, if_neg h, val_split, Fin.init_snoc, Fin.snoc_last]
    by_cases e : Fin.init j = Fin.init hid
    · have : j (Fin.last _) = hid (Fin.last _) + 1 := F2_ne fun e' => h (by rw [← Fin.snoc_init_self j, e, e', Fin.snoc_init_self])
      simp [e, this, val_revealTree]
    · simp [e, ih _ _ e]
variable {T} (hT : ∀ n p s, NoDraw (T n p s))
include hT
theorem noDraw_split (n skip x) : NoDraw (split T n skip x) :=
  noDraw_bind (noDraw_all fun _ => noDraw_ite trivial (hT ..)) fun _ => trivial
theorem noDraw_growTree : ∀ n, NoDraw (growTree T a δ n)
  | 0 => trivial
  | n + 1 => noDraw_bind (noDraw_growTree n) fun _ => noDraw_split hT ..
theorem noDraw_revealTree : ∀ n j, NoDraw (revealTree T a δ n j)
  | 0, _ => trivial
  | n + 1, _ => noDraw_bind (noDraw_revealTree n _) fun _ => noDraw_bind (hT ..) fun _ => trivial
theorem noDraw_regrowTree : ∀ n hid sib, NoDraw (regrowTree T n hid sib)
  | 0, _, _ => trivial
  | n + 1, _, _ => noDraw_bind (noDraw_bind (noDraw_regrowTree n ..) fun _ => noDraw_split hT ..) fun _ => trivial
end LeanForm

namespace Tr
variable {P ι Seed : Type} (X : P → Seed → Prog Z V (Seed × Seed)) (hid : ι → Prop)
theorem keys_grow (t : Tr P ι) (s : Seed) : (val g (t.grow X s)).map Prod.fst = t.leaves := by
  induction t generalizing s with
  | leaf x => rfl
  | node p l r hl hr => simp [grow, leaves, hl, hr]
theorem length_reveal (t : Tr P ι) (s : Seed) : (val g (t.reveal X hid s)).length = t.count hid := by
  induction t generalizing s with
  | leaf x => rw [reveal, count, val_pure]; split <;> rfl
  | node p l r hl hr => rw [reveal, count, val_ite]; split <;> simp [hl, hr]
theorem val_regrow (t : Tr P ι) (s : Seed) (rest : List Seed) : val g (t.regrow X hid (val g (t.reveal X hid s) ++ rest)) =
    some ((val g (t.grow X s)).filter (¬ hid ·.1), rest) := by
  induction t generalizing s rest with
  | leaf x => by_cases h : hid x <;> simp [regrow, reveal, grow, h]
  | node p l r hl hr =>
    rw [regrow, reveal]
    split
    · next h =>
      rw [List.filter_eq_self.2 fun y hy => by simpa using h _ (keys_grow g X _ s ▸ List.mem_map_of_mem hy)]
      simp
    · simp [grow, List.append_assoc, hl, hr]
variable {X} (hX : ∀ p s, NoDraw (X p s))
include hX
theorem noDraw_grow : ∀ (t : Tr P ι) s, NoDraw (t.grow X s)
  | leaf _, _ => trivial
  | node _ l r, _ => noDraw_bind (hX ..) fun _ => noDraw_bind (noDraw_grow l _) fun _ => noDraw_bind (noDraw_grow r _) fun _ => trivial
theorem noDraw_reveal : ∀ (t : Tr P ι) s, NoDraw (t.reveal X hid s)
  | leaf _, _ => trivial
  | node _ l r, _ => noDraw_ite trivial <| noDraw_bind (hX ..) fun _ => noDraw_bind (noDraw_reveal l _) fun _ =>
      noDraw_bind (noDraw_reveal r _) fun _ => trivial
theorem noDraw_regrow (t : Tr P ι) (o) : NoDraw (t.regrow X hid o) := by
  induction t generalizing o with
  | leaf x => trivial
  | node p l r hl hr =>
    refine noDraw_ite ?_ (noDraw_bind (hl _) fun y => ?_)
    · cases o.head?
      · trivial
      · exact noDraw_map _ (noDraw_grow hX ..)
    · split
      · refine noDraw_bind (hr _) fun y => ?_
        split <;> trivial
      · trivial
end Tr
theorem lookup_filter {ι β : Type} [BEq ι] [LawfulBEq ι] (p : ι → Bool) (l : List (ι × β)) {x : ι} (h : p x) :
    (l.filter (p ·.1)).lookup x = l.lookup x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨k, b⟩ := y
    by_cases e : x = k
    · subst e; simp [List.filter_cons, h]
    · have e' : (x == k) = false := by simpa using e
      rw [List.filter_cons]; split <;> simp [List.lookup_cons, e', ih]

variable (G : Gadget) (Head Tail Pad Seed Com : Type) [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com]
  [Inhabited Seed] [Inhabited Com] (dm ln : ℕ)
theorem leanCorrect : LeanCorrect G Head Tail Pad Com dm ln := fun _ _ _ T hT =>
  { grow := fun _ _ _ => noDraw_allD fun _ => noDraw_growTree _ _ (hT _ _) _
    reveal := fun _ _ _ _ => noDraw_map _ (noDraw_allD fun _ => noDraw_revealTree _ _ (hT _ _) ..)
    regrow := fun _ _ _ => noDraw_map _ (noDraw_allD fun _ => noDraw_regrowTree (hT _ _) ..)
    sum := fun g σ a δ i _ => by simpa [leanTrees] using sum_growTree g (T σ i) (a i) δ _
    some := fun g σ a δ c => by simp [leanTrees]
    opens := fun g σ a δ c o ho => by
      simp only [leanTrees, val_map, val_allD, Option.mem_def, Option.some.injEq] at ho ⊢
      cases ho
      exact ⟨_, rfl, fun i j h => val_regrowTree g (T σ i) (a i) δ _ _ _ h⟩ }
theorem wholeCorrect : WholeCorrect G Tail Pad Seed Com dm ln := fun _ _ _ _ t cap X hX =>
  { grow := fun _ _ _ => noDraw_bind (Tr.noDraw_grow (hX _) ..) fun _ => noDraw_bind (Tr.noDraw_grow (hX _) ..) fun _ => trivial
    reveal := fun _ _ _ _ => noDraw_ite trivial <| noDraw_bind (Tr.noDraw_reveal _ (hX _) ..) fun _ =>
      noDraw_bind (Tr.noDraw_reveal _ (hX _) ..) fun _ => trivial
    regrow := fun _ _ _ => noDraw_ite trivial <| noDraw_bind (Tr.noDraw_regrow _ (hX _) ..) fun y => by
      split
      · refine noDraw_bind (Tr.noDraw_regrow _ (hX _) ..) fun y => ?_
        split <;> trivial
      · trivial
    sum := fun _ _ _ _ _ _ => Subsingleton.elim _ _
    some := fun g σ a δ c => by
      simp only [wholeTree, val_ite, val_bind, val_pure, Fits]
      split <;> simp_all
    opens := fun g σ a δ c o ho => by
      simp only [wholeTree, val_bind, val_pure, Option.mem_def] at ho ⊢
      split at ho
      · cases ho
      rename_i hc
      rw [← Tr.length_reveal g (X σ) _ t.1 a.1, ← Tr.length_reveal g (X σ) _ t.2 a.2, ← List.length_append] at hc
      simp only [val_bind, val_pure] at ho
      cases ho
      have := Tr.val_regrow g (X σ) (fun x => x.2 = part c x.1) t.2 a.2 []
      rw [List.append_nil] at this
      simp only [if_neg hc, val_bind, Tr.val_regrow, this, val_pure, if_true, ← List.filter_append]
      exact ⟨_, rfl, fun i j h => congrArg (Option.getD · default)
        (lookup_filter (fun x : Σ i, Idx (G.n i) => @decide (¬ x.2 = part c x.1) (@instDecidableNot _ (propDecidable _))) _
          (x := ⟨i, j⟩) (by simpa using h))⟩ }
end Vrf.Vole
