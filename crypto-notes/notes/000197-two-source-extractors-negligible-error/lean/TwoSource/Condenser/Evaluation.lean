import TwoSource.Condenser.Elections
import Shared.Complexity.PolyTime.Calculus.Types

/-!
# Trees of polynomial size can be evaluated in polynomial time

The algorithm makes two passes, a layer at a time. It sends the labels down to the voters, and then the values up to
the roots.
-/

noncomputable section

namespace TwoSource.Elections

open Complexity

section

variable {α Label Seed Advice β : Type} (E : Elections α Label Seed Advice β)

/-- The positions below `N` that have the value 1 at each height, computed from those at height 0. -/
def ones (N : ℕ) (votes : List ℕ) : ℕ → List ℕ
  | 0 => (List.range N).filter (· ∈ votes)
  | i + 1 => (List.range N).filter fun pos => ∀ a < E.arity i, ¬pos * E.W + a ∈ ones N votes i

/-- The computation is right at every vertex whose whole subtree lies below `N`. -/
theorem mem_ones {x : α} {y : Label} {N : ℕ} {votes : List ℕ}
    (bottom : ∀ pos < N, pos ∈ votes ↔ E.value x 0 pos (E.label y 0 pos)) (i pos : ℕ)
    (inside : (pos + 1) * (E.W + E.W₀ + 1) ^ i ≤ N) : pos ∈ E.ones N votes i ↔ E.value x i pos (E.label y i pos) := by
  have lt {i pos : ℕ} (inside : (pos + 1) * (E.W + E.W₀ + 1) ^ i ≤ N) : pos < N :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans inside
  induction i generalizing pos with
  | zero => simpa [ones, lt inside] using bottom pos (lt inside)
  | succ i ih =>
    rw [ones, value, List.mem_filter, and_iff_right (List.mem_range.2 (lt inside)), decide_eq_true_iff]
    refine forall₂_congr fun a ha => not_congr ((ih _ (le_trans ?_ inside)).trans ?_)
    · rw [pow_succ', ← mul_assoc]
      have : a < E.W + E.W₀ := ha.trans_le (by unfold arity; split_ifs <;> omega)
      exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (pos * E.W₀), Nat.zero_le pos])
    · by_cases root : i = 2 * E.h
      · rw [label_top root.ge, label_top (by omega), childLabel_top root.ge]
      · rw [label_child (ha.trans_eq (ite_eq_right root))]

/-- Every label in a tree is the root's or a symbol. -/
theorem label_induction {P : Label → Prop} {y : Label} (root : P y) (symbols : ∀ j < E.h, ∀ f c, P (E.symbol j f c))
    (i pos : ℕ) : P (E.label y i pos) := by
  fun_induction E.label y i pos with
  | case1 i pos lt ih =>
    unfold childLabel
    split_ifs
    exacts [symbols _ (by omega) _ _, ih]
  | case2 => exact root

end

universe u

variable {A : Type u} {e : A → Tree} {α Label Seed Advice β : A → Type} [∀ a, Coded (Label a)]
  {E : ∀ a, Elections (α a) (Label a) (Seed a) (Advice a) (β a)} {x : ∀ a, α a} {y : ∀ a, Label a} {m N : A → ℕ}

/-- The trees have polynomial size, their labels are short, and one symbol or vote takes polynomial time. -/
structure Efficient (e : A → Tree) (E : ∀ a, Elections (α a) (Label a) (Seed a) (Advice a) (β a)) (x : ∀ a, α a)
    (y : ∀ a, Label a) : Prop where
  h : PTime e fun a => (E a).h
  W : PTime e fun a => (E a).W
  W₀ : PTime e fun a => (E a).W₀
  size : PBound e fun a => ((E a).W + (E a).W₀ + 1) ^ (E a).h
  root : PTime e y
  short : ∃ b, PBound e b ∧ ∀ a, ∀ j < (E a).h, ∀ f c, (enc ((E a).symbol j f c)).size ≤ b a
  symbol : ∃ f : ∀ a, ℕ → Label a → ℕ → Label a, (∀ a, ∀ j < (E a).h, (E a).symbol j = f a j) ∧
    PTime (ext (ext (ext e fun _ => ℕ) fun p => Label p.1) fun _ => ℕ) fun p => f p.1.1.1 p.1.1.2 p.1.2 p.2
  vote : PDec (ext (ext e fun _ => ℕ) fun p => Label p.1) fun p => (E p.1.1).value (x p.1.1) 0 p.1.2 p.2

/-- The first pass computes the labels of the voters. -/
theorem Efficient.labels (F : Efficient e E x y) (hN : PTime e N) :
    PTime e fun a => (List.range (N a)).map ((E a).label (y a) 0) := by
  obtain ⟨hh, hW, -, -, hy, ⟨b, hb, short⟩, ⟨f, agrees, hf⟩, -⟩ := F
  refine (PTime.recurrence_of_small (n := fun a => 2 * (E a).h)
    (σ := fun a k => (List.range (N a)).map ((E a).label (y a) (2 * (E a).h - k)))
    (f := fun a k above => (List.range (N a)).map fun pos =>
      if k % 2 = 1 ∧ k + 1 < 2 * (E a).h then
        f a ((2 * (E a).h - (k + 1)) / 2) (above.getD (pos / (E a).W) (y a)) (pos % ((E a).W * (E a).W))
      else above.getD (pos / (E a).W) (y a))
    (fun a k hk => List.map_congr_left fun pos hpos => ?_) (by ptime)
    (PTime.congr (f := fun a => (List.range (N a)).map fun _ => y a) (by ptime)
      fun a => List.map_congr_left fun _ _ => label_top le_rfl)
    (by ptime) ((hN.pbound.mul ((hy.size.add hb).add (.const 1))).add (.const 1)) fun a k _ => ?_).congr
    fun a => by rw [Nat.sub_self]
  · have parent : pos / (E a).W < N a := (Nat.div_le_self _ _).trans_lt (List.mem_range.1 hpos)
    have lookup (g : ℕ → Label a) : ((List.range (N a)).map g).getD (pos / (E a).W) (y a) = g (pos / (E a).W) := by
      simp [parent]
    rw [lookup, label_eq, show 2 * (E a).h - (k + 1) + 1 = 2 * (E a).h - k by omega, childLabel, agrees a _ (by omega)]
    exact if_congr (by omega) rfl rfl
  · refine (size_enc_list_le (k := (enc (y a)).size + b a) (List.forall_mem_map.2 fun pos _ => ?_)).trans_eq (by simp)
    exact (E a).label_induction (P := fun f => (enc f).size ≤ (enc (y a)).size + b a) (Nat.le_add_right _ _)
      (fun j hj f c => (short a j hj f c).trans (Nat.le_add_left _ _)) _ pos

/-- The second pass computes the results. -/
theorem Efficient.result (F : Efficient e E x y) (hm : PTime e m) :
    PTime e fun a => (E a).result (m a) (x a) (y a) := by
  classical
  have ⟨hh, hW, hW₀, size, hy, _, _, vote⟩ := F
  obtain ⟨N, hN, N_eq⟩ : ∃ N, PTime e N ∧ ∀ a, N a = m a * ((E a).W + (E a).W₀ + 1) ^ (2 * (E a).h + 1) :=
    ⟨fun a => m a * ((((E a).W + (E a).W₀ + 1) ^ (E a).h) ^ 2 * ((E a).W + (E a).W₀ + 1)), by ptime,
      fun a => by rw [pow_succ _ (2 * _), pow_mul']⟩
  obtain ⟨votes, hvotes, bottom⟩ : ∃ votes : A → List ℕ, PTime e votes ∧
      ∀ a, ∀ pos < N a, pos ∈ votes a ↔ (E a).value (x a) 0 pos ((E a).label (y a) 0 pos) := by
    have labels := F.labels hN
    refine ⟨fun a => (List.range (N a)).filter fun pos =>
      (E a).value (x a) 0 pos (((List.range (N a)).map ((E a).label (y a) 0)).getD pos (y a)), by ptime, ?_⟩
    intro a pos lt
    simp [lt]
  have top : PTime e fun a => (E a).ones (N a) (votes a) (2 * (E a).h + 1) := by
    refine PTime.recurrence_of_small (σ := fun a => (E a).ones (N a) (votes a))
      (f := fun a i below => (List.range (N a)).filter fun pos => ∀ c < (E a).arity i, ¬pos * (E a).W + c ∈ below)
      (fun _ _ _ => rfl) (by ptime) (by unfold ones; ptime) (by unfold arity; ptime) hN.range.size fun a i _ => ?_
    cases i <;> exact size_enc_le_of_sublist List.filter_sublist
  refine PTime.congr (f := fun a (r : Fin (m a)) =>
    if r.1 ∈ (E a).ones (N a) (votes a) (2 * (E a).h + 1) then (1 : ZMod 2) else 0) (by ptime)
    fun a => funext fun r => if_congr ?_ rfl rfl
  rw [(E a).mem_ones (bottom a) _ r ((Nat.mul_le_mul_right _ r.2).trans (N_eq a).ge), label_top (Nat.le_succ _)]

end TwoSource.Elections
