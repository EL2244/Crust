import Shared.Probability.Basic

/-!
# Inputs as bags of values

An algorithm that shuffles its positions sees only the multiset, or bag, of the values. A hybrid is a fixed bag together
with some *free* positions, which take independent values from a pool. If the algorithm also shuffles the values, then only
the multiplicities matter.
-/

noncomputable section
namespace CollisionMemory
open Finset Function
variable {X Y V : Type}

/-- The bag of the values of a function. -/
def bag [Fintype X] (f : X → Y) : Multiset Y := univ.val.map f

theorem bag_eq_add [Fintype X] [DecidableEq X] (s : Finset X) (f : X → Y) : bag f = s.val.map f + sᶜ.val.map f := by
  rw [← Multiset.map_add]
  exact congrArg (fun t : Finset X => t.val.map f) (show univ = s.disjUnion sᶜ disjoint_compl_right by simp)

/-! ## Free positions -/

/-- A bag of `r` independent values. -/
def sample (μ : Law Y) : ℕ → Law (Multiset Y)
  | 0 => Law.pure 0
  | r + 1 => μ.bind fun y => (sample μ r).map (y ::ₘ ·)

/-- The mean of `a` on the bag `m` together with `r` free positions. -/
def withFree (μ : Law Y) (r : ℕ) (a : Multiset Y → ℝ) (m : Multiset Y) : ℝ := (sample μ r).ex fun u => a (m + u)

variable (μ κ : Law Y) (a : Multiset Y → ℝ)

@[simp] theorem withFree_zero : withFree μ 0 a = a := funext fun m => congrArg a (add_zero m)

theorem withFree_succ (r : ℕ) (m : Multiset Y) : withFree μ (r + 1) a m = μ.ex fun y => withFree μ r a (y ::ₘ m) := by
  simp only [withFree, sample, Law.ex_bind, Law.ex_map, Multiset.add_cons, Multiset.cons_add]

theorem withFree_withFree (r s : ℕ) : withFree μ r (withFree μ s a) = withFree μ (s + r) a := by
  induction r with
  | zero => exact withFree_zero _ _
  | succ r ih => ext m; rw [← add_assoc, withFree_succ, withFree_succ, ih]

theorem withFree_map (ν : Law V) (ι : V → Y) (r : ℕ) (m : Multiset Y) :
    withFree (ν.map ι) r a m = (sample ν r).ex fun u => a (m + u.map ι) := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    simp only [withFree_succ, ih, sample, Law.ex_bind, Law.ex_map, Multiset.map_cons, Multiset.add_cons, Multiset.cons_add]

/-- The values of a random function on `s` are a sample, which is independent of its other values. -/
theorem ex_values_on [Fintype X] [DecidableEq X] (s : Finset X) (ψ : (X → Y) → Multiset Y → ℝ)
    (others : ∀ f, ∀ i ∈ s, ∀ y, ψ (update f i y) = ψ f) :
    (μ.iid X).ex (fun f => ψ f (s.val.map f)) = (μ.iid X).ex fun f => (sample μ #s).ex (ψ f) := by
  induction s using Finset.cons_induction generalizing ψ with
  | empty => rfl
  | cons i s new ih =>
    have same (f : X → Y) (y : Y) : s.val.map (update f i y) = s.val.map f :=
      Multiset.map_congr rfl fun j hj => update_of_ne (ne_of_mem_of_not_mem hj new) _ _
    rw [Law.ex_pi_update _ i]
    simp only [others _ i (mem_cons_self _ _), cons_val, Multiset.map_cons, update_self, same, card_cons]
    refine (ih (fun f m => μ.ex fun y => ψ f (y ::ₘ m)) fun f j hj y => ?_).trans (Law.ex_congr _ fun f => Law.ex_comm _ _ _)
    simp only [others f j (mem_cons_of_mem hj)]

theorem ex_values_eq_sample [Fintype X] [DecidableEq X] (s : Finset X) :
    (μ.iid X).ex (fun f => a (s.val.map f)) = (sample μ #s).ex a :=
  (ex_values_on μ s (fun _ => a) fun _ _ _ _ => rfl).trans (Law.ex_const _ _)

/-- The mean of `a` on the bag `m` together with `p` free pairs and `r` free positions. The two positions of a free pair
share one random value. -/
def withPairs (p r : ℕ) (m : Multiset Y) : ℝ := (sample μ p).ex fun u => withFree μ r a (m + (u + u))

/-- Repeating the values of a random function on `s` makes them free pairs. -/
theorem ex_repeat_on [Fintype X] [DecidableEq X] (s : Finset X) (r : ℕ) (m : Multiset Y) :
    (μ.iid X).ex (fun f => withFree μ r a (m + (s.val.map f + bag f))) = withPairs μ a #s (r + #sᶜ) m := by
  have rest := ex_values_on μ sᶜ (fun f v => withFree μ r a (m + (s.val.map f + s.val.map f) + v)) fun f i hi y => by
    have : s.val.map (update f i y) = s.val.map f :=
      Multiset.map_congr rfl fun j hj => update_of_ne (ne_of_mem_of_not_mem hj (mem_compl.1 hi)) _ _
    simp only [this]
  rw [withPairs, ← ex_values_eq_sample, ← withFree_withFree]
  exact Eq.trans (by simp only [bag_eq_add s, add_assoc]) rest

/-! ## The effect of one collision -/

/-- Two positions are added to the bag `m`. This compares giving them one common value with giving them independent ones. -/
def pairEffect (m : Multiset Y) : ℝ :=
  κ.ex (fun y => a (y ::ₘ y ::ₘ m)) - κ.ex fun y => κ.ex fun y' => a (y ::ₘ y' ::ₘ m)

theorem ex_pairEffect {C : Type} (ν : Law C) (a : C → Multiset Y → ℝ) (m : C → Multiset Y) :
    ν.ex (fun c => pairEffect κ (a c) (m c)) = pairEffect κ (fun v => ν.ex fun c => a c (v + m c)) 0 := by
  simp only [pairEffect, Law.ex_sub, Multiset.cons_add, zero_add]
  rw [Law.ex_comm ν, Law.ex_comm ν]
  exact congrArg _ (κ.ex_congr fun _ => Law.ex_comm _ _ _)

theorem withFree_pairEffect (r : ℕ) (m : Multiset Y) : withFree μ r (pairEffect κ a) m = pairEffect κ (withFree μ r a) m := by
  rw [withFree, ex_pairEffect]
  simp only [pairEffect, withFree, Multiset.cons_add, zero_add]

end CollisionMemory
