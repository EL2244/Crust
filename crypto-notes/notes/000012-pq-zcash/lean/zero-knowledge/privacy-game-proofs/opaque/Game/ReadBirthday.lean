import Ledger.IdealToBound
/-! # The birthday bound for points that are read one after another -/
namespace PrivacyGame
open Hide Function
variable {ι : Type} [DecidableEq ι] {N : Nat}
theorem Ex_div (l : List ι) (c : ℚ) : ∀ f : (ι → Nat) → ℚ, Ex N l (fun ω => f ω / c) = Ex N l f / c := by
  induction l with
  | nil => intro; rfl
  | cons x l ih => intro f; simp only [Ex, ih, avg, ← Finset.sum_div]; ring
theorem Ex_sum {κ} (hN : 0 < N) (l : List ι) (f : κ → (ι → Nat) → ℚ) (F : Finset κ) :
    Ex N l (fun ω => ∑ c ∈ F, f c ω) = ∑ c ∈ F, Ex N l (f c) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using Ex_const hN l 0
  | insert a F h ih => simp only [Finset.sum_insert h, Ex_add, ih]
theorem ite_and_mul_zero' (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℚ) else 0) = (if p then 1 else 0) * if q then 1 else 0 := by by_cases p <;> by_cases q <;> simp [*]
theorem avg_hit (p : Prop) [Decidable p] (hN : 0 < N) (x : Nat) :
    avg N (fun y => if p ∧ y = x then 1 else 0) ≤ avg N fun _ => (if p then 1 else 0) / N := by
  rw [avg_const hN, avg]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases h : p <;> simp [h]; split <;> simp
variable {s : (ι → Nat) → List ι} (hs : ∀ ω c v, c ∉ s ω → s (update ω c v) = s ω) (hN : 0 < N)
include hs
theorem mem_upd (ω c v) : c ∈ s (update ω c v) ↔ c ∈ s ω :=
  not_iff_not.1 ⟨fun h => by have := hs _ c (ω c) h; rw [update_idem, update_eq_self] at this; rwa [this],
    fun h => hs ω c v h ▸ h⟩
include hN
theorem hit_zero {l : List ι} {c} (m : c ∈ l) :
    Ex N l (fun ω => if c ∈ s ω ∧ ω c = 0 then 1 else 0) ≤ Ex N l fun ω => (if c ∈ s ω then 1 else 0) / N := by
  rw [Ex_front l c m, Ex_front l c m, ← Ex_avg, ← Ex_avg]
  exact Ex_mono _ fun ω => by simpa only [mem_upd hs, update_self] using avg_hit _ hN 0
theorem hit_pair {l : List ι} {c d} (m : c ∈ l) (m' : d ∈ l) (n : c ≠ d) :
    Ex N l (fun ω => if (c ∈ s ω ∧ d ∈ s ω) ∧ ω c = ω d then 1 else 0) ≤
      Ex N l fun ω => (if c ∈ s ω ∧ d ∈ s ω then 1 else 0) / N := by
  have m' := (List.mem_erase_of_ne n.symm).2 m'
  simp only [Ex_front l c m, Ex_front _ d m', ← Ex_avg]
  refine Ex_mono _ fun ω => ?_
  have e : ∀ x y, d ∈ s (update (update ω d y) c x) ↔ d ∈ s (update ω c x) := fun x y => by rw [update_comm n.symm, mem_upd hs]
  simp only [mem_upd hs, e, update_self, update_of_ne n.symm]
  by_cases a : ∀ y, c ∈ s (update ω d y)
  · simp only [a, true_and]
    exact avg_mono fun x _ => by simpa only [@eq_comm _ x] using avg_hit (d ∈ s (update ω c x)) hN x
  by_cases b : ∀ x, d ∈ s (update ω c x)
  · simp only [b, and_true]; rw [avg_comm, avg_comm (f := fun _ _ => _ / _)]; exact avg_mono fun y _ => avg_hit (c ∈ s (update ω d y)) hN y
  obtain ⟨y, a⟩ := not_forall.1 a; obtain ⟨x, b⟩ := not_forall.1 b
  have : ∀ z, c ∉ s (update ω d z) := fun z => by
    rw [← mem_upd hs _ c x, update_comm n.symm, hs _ _ _ b] at a ⊢; exact a
  simp [this]
/-- two of the points read have one value, or one has value 0, with probability at most E[q²] / N -/
theorem birthday {l : List ι} (hl : ∀ ω, (∀ c, ω c < N) → s ω ⊆ l) :
    Ex N l (fun ω => if ∃ c ∈ s ω, ω c = 0 ∨ ∃ d ∈ s ω, c ≠ d ∧ ω c = ω d then 1 else 0) ≤
      Ex N l (fun ω => (s ω).dedup.length ^ 2) / N := by
  let F := l.toFinset
  refine (Ex_mono' hN l (g := fun ω => ∑ c ∈ F, ∑ d ∈ F, if (c ∈ s ω ∧ d ∈ s ω) ∧ ω c = if c = d then 0 else ω d
    then 1 else 0) fun ω o => ?_).trans (le_trans (b := Ex N l fun ω => ∑ c ∈ F, ∑ d ∈ F,
      (if c ∈ s ω ∧ d ∈ s ω then 1 else 0) / N) ?_ ?_)
  · split
    swap; positivity
    obtain ⟨c, d, a, b, e⟩ : ∃ c d, c ∈ s ω ∧ d ∈ s ω ∧ ω c = if c = d then 0 else ω d := by
      obtain ⟨c, a, e | ⟨d, b, n, e⟩⟩ := ‹∃ _, _›
      exacts [⟨c, c, a, a, by simp [e]⟩, ⟨c, d, a, b, by simp [n, e]⟩]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (List.mem_toFinset.2 (hl ω o a)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (List.mem_toFinset.2 (hl ω o b)))
    rw [if_pos ⟨⟨a, b⟩, e⟩]
  · simp only [Ex_sum hN]
    refine Finset.sum_le_sum fun c a => Finset.sum_le_sum fun d b => ?_
    by_cases n : c = d
    · subst n; simpa only [and_self, if_true] using hit_zero hs hN (List.mem_toFinset.1 a)
    · simpa only [if_neg n] using hit_pair hs hN (List.mem_toFinset.1 a) (List.mem_toFinset.1 b) n
  · rw [← Ex_div]
    refine Ex_mono l fun ω => ?_
    have : (∑ c ∈ F, if c ∈ s ω then (1 : ℚ) else 0) ≤ (s ω).dedup.length := by
      rw [Finset.sum_boole, ← List.card_toFinset]
      exact Nat.cast_le.2 (Finset.card_le_card fun c m => List.mem_toFinset.2 (Finset.mem_filter.1 m).2)
    simp only [← Finset.sum_div, ite_and_mul_zero', ← Finset.mul_sum, ← Finset.sum_mul, sq]
    exact div_le_div_of_nonneg_right (mul_self_le_mul_self (by positivity) this) (by positivity)
#print axioms birthday
end PrivacyGame
