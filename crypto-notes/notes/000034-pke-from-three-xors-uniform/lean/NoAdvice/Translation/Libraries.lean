import NoAdvice.Method.Coins
import Shared.Complexity.PolyTime.Bridge
import Shared.Cryptography.Definitions.Algorithms
import Shared.Probability.Basic

/-! # Probability and polynomial time in the two libraries

The statements use the shared library. The proofs stand on Three XORs, and so use its library Foundations, in the
namespace `Pke`. Both have finite laws, and both have a calculus of polynomial time on binary trees. They agree. -/

noncomputable section
namespace NoAdvice.Paper
open Complexity Cryptography

/-! ## Uniform laws -/

theorem ex_unif_eq {Ω : Type} [Finite Ω] [Nonempty Ω] (φ : Ω → ℝ) : (Pke.unif Ω).ex φ = (unif Ω).ex φ := by
  have := Fintype.ofFinite Ω
  rw [ex_unif, Pke.ex_unif, Finset.expect_eq_sum_div_card, Finset.card_univ]

theorem pr_unif_same {Ω : Type} [Finite Ω] [Nonempty Ω] (E : Ω → Prop) : (Pke.unif Ω).pr E = (unif Ω).pr E :=
  ex_unif_eq _

/-! ## Trees and programs -/

/-- The same tree, in the shared library. -/
def sharedTree : Pke.Unif.Tree → Complexity.Tree
  | .nil => .nil
  | .node l r => .node (sharedTree l) (sharedTree r)

/-- The same tree, in Foundations. -/
def ownTree : Complexity.Tree → Pke.Unif.Tree
  | .nil => .nil
  | .node l r => .node (ownTree l) (ownTree r)

def sharedTerm : Pke.Unif.Term → Complexity.Term
  | .id => .id | .nil => .nil | .fst => .fst | .snd => .snd
  | .pair f g => .pair (sharedTerm f) (sharedTerm g)
  | .comp f g => .comp (sharedTerm f) (sharedTerm g)
  | .ite c f g => .ite (sharedTerm c) (sharedTerm f) (sharedTerm g)
  | .loop c f => .loop (sharedTerm c) (sharedTerm f)

def ownTerm : Complexity.Term → Pke.Unif.Term
  | .id => .id | .nil => .nil | .fst => .fst | .snd => .snd
  | .pair f g => .pair (ownTerm f) (ownTerm g)
  | .comp f g => .comp (ownTerm f) (ownTerm g)
  | .ite c f g => .ite (ownTerm c) (ownTerm f) (ownTerm g)
  | .loop c f => .loop (ownTerm c) (ownTerm f)

@[simp] theorem ownTree_sharedTree (x) : ownTree (sharedTree x) = x := by
  induction x <;> simp [sharedTree, ownTree, *]

@[simp] theorem size_sharedTree (x) : (sharedTree x).size = x.size := by
  induction x <;> simp [sharedTree, Complexity.Tree.size, Pke.Unif.Tree.size, *]

@[simp] theorem size_ownTree (x) : (ownTree x).size = x.size := by
  induction x <;> simp [ownTree, Complexity.Tree.size, Pke.Unif.Tree.size, *]

theorem word_sharedTree (x) : (sharedTree x).word = x.word := by
  induction x <;> simp [sharedTree, Complexity.Tree.word, Pke.Unif.Tree.word, *]

theorem sharedTree_ofList (l) : sharedTree (.ofList l) = .ofList (l.map sharedTree) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (Complexity.Tree.node _) ih

theorem eval_sharedTerm {t x y s} (h : Pke.Unif.Eval t x y s) :
    Eval (sharedTerm t) (sharedTree x) (sharedTree y) s := by
  have ne {b} (h : b ≠ .nil) : sharedTree b ≠ .nil := by cases b <;> simp_all [sharedTree]
  induction h with
  | id => exact .id
  | nil => exact .nil
  | @fst x => cases x <;> exact .fst
  | @snd x => cases x <;> exact .snd
  | @pair _ _ x _ _ _ _ _ _ f g => exact size_sharedTree x ▸ .pair f g
  | comp _ _ g f => exact .comp g f
  | yes _ h _ c f => exact .yes c (ne h) f
  | no _ _ c g => exact .no c g
  | done _ c => exact .done c
  | again _ h _ _ c f rest => exact .again c (ne h) f rest

theorem eval_ownTerm {t x y s} (h : Eval t x y s) : Pke.Unif.Eval (ownTerm t) (ownTree x) (ownTree y) s := by
  have ne {b} (h : b ≠ .nil) : ownTree b ≠ .nil := by cases b <;> simp_all [ownTree]
  induction h with
  | id => exact .id
  | nil => exact .nil
  | @fst x => cases x <;> exact .fst
  | @snd x => cases x <;> exact .snd
  | @pair _ _ x _ _ _ _ _ _ f g => exact size_ownTree x ▸ .pair f g
  | comp _ _ g f => exact .comp g f
  | yes _ h _ c f => exact .yes c (ne h) f
  | no _ _ c g => exact .no c g
  | done _ c => exact .done c
  | again _ h _ _ c f rest => exact .again c (ne h) f rest

theorem ptree_iff {α : Type} {e g : α → Pke.Unif.Tree} :
    PTree (fun a => sharedTree (e a)) (fun a => sharedTree (g a)) ↔ Pke.Unif.PTree e g :=
  ⟨fun ⟨t, s, short, runs⟩ => ⟨ownTerm t, s, short.imp fun _ h => by simpa using h,
      fun a => by simpa using eval_ownTerm (runs a)⟩,
    fun ⟨t, s, short, runs⟩ => ⟨sharedTerm t, s, short.imp fun _ h => by simpa using h,
      fun a => eval_sharedTerm (runs a)⟩⟩

/-! ## Codes -/

/-- Both libraries write the elements of β in the same way. -/
class SameCodes (β : Type) [Coded β] [Pke.Unif.Coded β] : Prop where
  same : ∀ b : β, sharedTree (Pke.Unif.enc b) = enc b

section
variable {β γ : Type} [Coded β] [Pke.Unif.Coded β] [SameCodes β] [Coded γ] [Pke.Unif.Coded γ] [SameCodes γ]
  {δ : β → Type} [∀ b, Coded (δ b)] [∀ b, Pke.Unif.Coded (δ b)] [∀ b, SameCodes (δ b)]
open SameCodes (same)

instance : SameCodes Unit := ⟨fun _ => rfl⟩
instance : SameCodes Bool := ⟨by rintro (_ | _) <;> rfl⟩
instance : SameCodes ℕ := ⟨fun _ => (sharedTree_ofList _).trans (congrArg _ List.map_replicate)⟩
instance {n : ℕ} : SameCodes (Fin n) := ⟨fun i => same i.val⟩
instance : SameCodes F2 := ⟨fun b => same b.val⟩
instance : SameCodes (β × γ) := ⟨fun p => congrArg₂ Complexity.Tree.node (same p.1) (same p.2)⟩
instance : SameCodes (Σ b, δ b) := ⟨fun p => congrArg₂ Complexity.Tree.node (same p.1) (same p.2)⟩
instance : SameCodes (Option β) := ⟨fun | none => rfl | some b => congrArg (Complexity.Tree.node · .nil) (same b)⟩
instance : SameCodes (β ⊕ γ) := ⟨fun
  | .inl b => congrArg (Complexity.Tree.node .nil) (same b)
  | .inr c => congrArg (Complexity.Tree.node (.node .nil .nil)) (same c)⟩
instance : SameCodes (List β) :=
  ⟨fun _ => (sharedTree_ofList _).trans (congrArg _ (List.map_map.trans (List.map_congr_left fun b _ => same b)))⟩

/-- Both list a finite type in the same order. -/
theorem allOf_same [Finite β] : Pke.Unif.allOf β = allOf β := by
  refine List.Perm.eq_of_pairwise (le := fun x y : β => enc x ≤ enc y)
    (fun _ _ _ _ h h' => enc_injective (le_antisymm h h')) ((Pke.Unif.pairwise_sorted _).imp fun {x y} h => ?_)
    (pairwise_sorted _) ((List.perm_ext_iff_of_nodup Pke.Unif.nodup_allOf nodup_allOf).2 (by simp))
  show (enc x).word ≤ (enc y).word
  rwa [← same, ← same, word_sharedTree, word_sharedTree]

instance [Finite β] : SameCodes (∀ b, δ b) :=
  ⟨fun f => (same ((Pke.Unif.allOf β).map fun b => (⟨b, f b⟩ : Σ b, δ b))).trans (by rw [allOf_same]; rfl)⟩

/-! ## Polynomial time -/

theorem polyTime_iff {f : ∀ b, δ b} : PolyTime f ↔ Pke.Unif.PTime Pke.Unif.enc f := by
  rw [polyTime_iff_ptime, Pke.Unif.PTime, ← ptree_iff]
  simp only [same, PTime]

/-- **What a machine computes in polynomial time is what the calculus of Foundations computes.** -/
theorem efficient_iff {Y : β → Type} [∀ b, Coded (Y b)] [∀ b, Pke.Unif.Coded (Y b)] [∀ b, SameCodes (Y b)]
    {f : ∀ b, δ b → Y b} : Efficient f ↔ Pke.Unif.PTime (Pke.Unif.ext Pke.Unif.enc δ) fun p => f p.1 p.2 :=
  polyTime_iff (β := Σ b, δ b) (δ := fun p => Y p.1)

end
end NoAdvice.Paper
