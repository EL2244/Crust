import QuantumEvenMansour.Majority.Vote
import QuantumEvenMansour.Majority.Swaps
import QuantumEvenMansour.Majority.Pairs

/-! # The majority operator

The rounds in `R` vote on where to swap a pair of paths, and disjoint pairs hold their votes side by side
(Definition 7.2). The result is reversible, and it exchanges the last points of each pair just as a single swap would
(Lemma 7.3 (a) and (b)). -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
open scoped BigOperators
variable {X : Type} [DecidableEq X] {ℓ : ℕ} {R : Finset (Fin ℓ)} {μ : Finset (X × X)} {e e' : X × X}

/-! ## One pair -/

/-- The majority of the swaps of the pair of paths `e` in the rounds `R`. -/
def majority (R : Finset (Fin ℓ)) (e : X × X) : Operator (Layers ℓ X) :=
  vote (fun c => twist c (swap e.1 e.2)) R.toList 0

theorem twist_swap_self (c : Fin ℓ) (a b : X) (H : Layers ℓ X) : twist c (swap a b) (twist c (swap a b) H) = H := by
  rw [twist_twist, swap_mul_self, twist_one]

/-- It is reversible. -/
theorem expect_majority_sq [Fintype X] (odd : #R % 2 = 1) (e : X × X) (f : Layers ℓ X → ℝ) :
    𝔼 H : Layers ℓ X, majority R e f H ^ 2 = 𝔼 H : Layers ℓ X, f H ^ 2 :=
  expect_vote_sq (fun c => twist_swap_self c _ _) (fun c c' => twist_comm c c' rfl) _ _ f (by rw [length_toList]; omega)

/-- It does to a factor `u` what each of the swaps does. -/
theorem majority_mul {u u' : Layers ℓ X → ℝ} (h : ∀ c H, u (twist c (swap e.1 e.2) H) = u' H) (f : Layers ℓ X → ℝ) :
    majority R e (fun H => u H * f H) = fun H => u' H * majority R e f H :=
  vote_mul h (fun c H => by rw [← h c, twist_swap_self]) _ f

/-- It leaves a function alone if most of the rounds do. -/
theorem majority_eq_self {f : Layers ℓ X → ℝ} {unseen : Finset (Fin ℓ)} (sub : unseen ⊆ R) (most : #R < 2 * #unseen)
    (fixed : ∀ c ∈ unseen, ∀ H, f (twist c (swap e.1 e.2) H) = f H) : majority R e f = f := by
  have count : R.toList.countP (fun c => decide (c ∈ unseen)) = #unseen := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_toList R).filter _)]
    congr 1
    ext c
    simp only [List.mem_toFinset, List.mem_filter, mem_toList, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  exact vote_eq_self (fun c c' => twist_comm c c' rfl) (fun c => decide (c ∈ unseen)) _ _ f
    (fun c hc => fixed c (of_decide_eq_true hc)) (by rw [count, length_toList]; omega)

theorem majority_commute (h : swap e.1 e.2 * swap e'.1 e'.2 = swap e'.1 e'.2 * swap e.1 e.2) :
    Commute (majority R e) (majority R e') := by
  have passes (c : Fin ℓ) (f : Layers ℓ X → ℝ) :
      majority R e f ∘ twist c (swap e'.1 e'.2) = majority R e (f ∘ twist c (swap e'.1 e'.2)) :=
    vote_comm (LinearMap.funLeft ℝ ℝ (twist c (swap e'.1 e'.2))) _
      (fun c' _ g => funext fun H => congrArg g (twist_comm c' c h H)) _ f
  exact LinearMap.ext fun f => vote_comm (majority R e) _ (fun c _ g => (passes c g).symm) _ f

/-! ## Many pairs -/

/-- The product of the majorities of the pairs in `μ`. -/
def majorities (R : Finset (Fin ℓ)) (μ : Finset (X × X)) : Operator (Layers ℓ X) := (μ.toList.map (majority R)).prod

@[simp] theorem majorities_empty (f : Layers ℓ X → ℝ) : majorities R ∅ f = f := by
  rw [majorities, toList_empty]
  rfl

theorem majorities_insert (h : DisjointPairs (insert e μ)) (new : e ∉ μ) (f : Layers ℓ X → ℝ) :
    majorities R (insert e μ) f = majority R e (majorities R μ f) :=
  LinearMap.congr_fun (prod_toList_insert (majority R) new fun _ hb _ hc => majority_commute (h.commute hb hc)) f

theorem majorities_insert' (h : DisjointPairs (insert e μ)) (new : e ∉ μ) (f : Layers ℓ X → ℝ) :
    majorities R (insert e μ) f = majorities R μ (majority R e f) := by
  have comm : Commute (majority R e) (majorities R μ) := Commute.list_prod_right _ _ fun A hA => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hA
    exact majority_commute (h.commute (mem_insert_self e μ) (mem_insert_of_mem (mem_toList.1 he')))
  exact (majorities_insert h new f).trans (LinearMap.congr_fun comm.eq f)

theorem majorities_union {ν : Finset (X × X)} (h : DisjointPairs (μ ∪ ν)) (apart : Disjoint μ ν) (f : Layers ℓ X → ℝ) :
    majorities R (μ ∪ ν) f = majorities R μ (majorities R ν f) := by
  induction μ using Finset.induction_on with
  | empty => simp
  | insert e μ new ih =>
    have left := h.mono subset_union_left
    rw [disjoint_insert_left] at apart
    rw [insert_union] at h ⊢
    rw [majorities_insert h (by simp [new, apart.1]), ih (h.mono (subset_insert _ _)) apart.2, majorities_insert left new]

/-- **Lemma 7.3 (a).** The product is reversible. -/
theorem expect_majorities_sq [Fintype X] (odd : #R % 2 = 1) (μ : Finset (X × X)) (f : Layers ℓ X → ℝ) :
    𝔼 H : Layers ℓ X, majorities R μ f H ^ 2 = 𝔼 H : Layers ℓ X, f H ^ 2 := by
  unfold majorities
  induction μ.toList with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, expect_majority_sq odd, ih]

theorem majorities_eq_self (h : DisjointPairs μ) {f : Layers ℓ X → ℝ} (fixed : ∀ e ∈ μ, majority R e f = f) :
    majorities R μ f = f := by
  induction μ using Finset.induction_on with
  | empty => simp
  | insert e μ new ih =>
    rw [majorities_insert h new, ih (h.mono (subset_insert _ _)) fun e' he' => fixed e' (mem_insert_of_mem he'),
      fixed e (mem_insert_self e μ)]

/-- It fixes the constant functions. -/
theorem majorities_const (odd : #R % 2 = 1) (h : DisjointPairs μ) (a : ℝ) :
    majorities R μ (fun _ => a) = fun _ => a :=
  majorities_eq_self h fun _ _ => majority_eq_self (subset_refl R) (by omega) fun _ _ _ => rfl

/-- A factor that no swap changes can be taken out. -/
theorem majorities_mul (h : DisjointPairs μ) {u : Layers ℓ X → ℝ}
    (fixed : ∀ e ∈ μ, ∀ c H, u (twist c (swap e.1 e.2) H) = u H) (f : Layers ℓ X → ℝ) :
    majorities R μ (fun H => u H * f H) = fun H => u H * majorities R μ f H := by
  induction μ using Finset.induction_on with
  | empty => simp
  | insert e μ new ih =>
    rw [majorities_insert h new, majorities_insert h new,
      ih (h.mono (subset_insert _ _)) fun e' he' => fixed e' (mem_insert_of_mem he'),
      majority_mul (fixed e (mem_insert_self e μ))]

/-- **Lemma 7.3 (b).** The product makes the lie true: a factor that depends on the ends of the paths, with the last
points of each pair exchanged, becomes the same factor of the true ends. -/
theorem majorities_mul_ends (h : DisjointPairs μ) (u : Perm X → Perm X → ℝ) (f : Layers ℓ X → ℝ) :
    majorities R μ (fun H => u (H 0) (H (Fin.last ℓ) * exchange μ) * f H) =
      fun H => u (H 0) (H (Fin.last ℓ)) * majorities R μ f H := by
  induction μ using Finset.induction_on generalizing f with
  | empty => simp
  | insert e μ new ih =>
    have one := majority_mul (R := R) (e := e) (u := fun H => u (H 0) (H (Fin.last ℓ) * exchange (insert e μ)))
      (u' := fun H => u (H 0) (H (Fin.last ℓ) * exchange μ))
      (fun c H => by simp only [twist_first, twist_last, exchange_insert h new, mul_assoc, swap_mul_self_mul]) f
    rw [majorities_insert' h new, majorities_insert' h new, one, ih (h.mono (subset_insert _ _))]

/-- The same for any dependence on the ends. -/
theorem majorities_ends [Fintype X] (h : DisjointPairs μ) (F : Perm X → Perm X → Layers ℓ X → ℝ) (H : Layers ℓ X) :
    majorities R μ (fun H => F (H 0) (H (Fin.last ℓ) * exchange μ) H) H =
      majorities R μ (F (H 0) (H (Fin.last ℓ))) H := by
  have restrict (f : Layers ℓ X → ℝ) :=
    congrFun (majorities_mul_ends (R := R) h (fun σ τ => if σ = H 0 ∧ τ = H (Fin.last ℓ) then 1 else 0) f) H
  simp only [and_self, ite_true, one_mul] at restrict
  rw [← restrict, ← restrict (F _ _)]
  refine congrArg (majorities R μ · H) (funext fun H' => ?_)
  split_ifs with same
  · rw [same.1, same.2]
  · rw [zero_mul, zero_mul]

end QuantumEvenMansour.Majority
