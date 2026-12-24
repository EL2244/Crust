import ThresholdCircuits.Tower.Sorting
import Shared.Probability.Birthday

/-!
# Sorting checks the reads from a random memory

Each position of a cube holds a message, which claims that a memory has a certain value at a certain address. We want
the probability that a uniformly random memory agrees with all claims. After the messages are sorted by address, this is
a product of local factors: equal addresses must have equal values, and each repeated address saves one factor
`1 / |Val|`.
-/

noncomputable section

namespace ThresholdCircuits.Sorting

open Complexity.Batcher
open Finset hiding sort

variable {Msg Addr Val : Type} {d : ℕ} [Fintype Addr] [DecidableEq Addr] [Fintype Val] [DecidableEq Val] [Nonempty Val]

/-- Consistent claims hold with probability `1 / |Val|` for each different address. -/
theorem pr_agree {M : ℕ} (a : Fin M → Addr) (c : Fin M → Val)
    (consistent : ∀ x, (∃ y < x, a y = a x) → ∃ y < x, a y = a x ∧ c y = c x) :
    (Fintype.card Val : ℝ) ^ M * (unif (Addr → Val)).pr (fun z => ∀ x, z (a x) = c x) =
      ∏ x, if ∃ y < x, a y = a x then (Fintype.card Val : ℝ) else 1 := by
  -- Only the first claim about each address matters.
  let First := {x // ¬∃ y < x, a y = a x}
  have inj : Function.Injective fun x : First => a x := .of_lt_imp_ne fun x y lt e => y.2 ⟨x, lt, e⟩
  have same (z : Addr → Val) : (∀ x, z (a x) = c x) ↔ ∀ x : First, z (a x) = c x := by
    refine ⟨fun h x => h x, fun h x => ?_⟩
    induction x using WellFoundedLT.induction with | _ x ih
    by_cases repeated : ∃ y < x, a y = a x
    · obtain ⟨y, lt, ea, ec⟩ := consistent x repeated
      rw [← ea, ← ec, ih y lt]
    · exact h ⟨x, repeated⟩
  rw [Law.pr_congr _ same, pr_fun_forall_eq inj, ← prod_filter, prod_const, mul_one_div, div_eq_iff (by positivity),
    ← pow_add, Fintype.card_subtype, card_filter_add_card_filter_not, card_fin]

variable (addr : Msg → Addr) (val : Msg → Val) (key : Addr → ℕ) (d)

/-- What a position holds before and after each layer. -/
abbrev History (Msg : Type) : Type := Fin ((masks d).length + 1) → Msg

/-- The local factor at the position `x`. It sees its own history, and that of its partner in each layer. -/
def checker [DecidableEq Msg] (x : ℕ → Bool) (own : History d Msg)
    (other : Fin (masks d).length → History d Msg) : ℤ :=
  if ∀ l, own l.succ = select (key ∘ addr) (x (masks d)[l].log2) (own l.castSucc) (other l l.castSucc) then
    if ∀ l, addr (other l (.last _)) = addr (own (.last _)) → val (other l (.last _)) = val (own (.last _)) then
      if ∃ l, x (masks d)[l].log2 = true ∧ addr (other l (.last _)) = addr (own (.last _)) then Fintype.card Val else 1
    else 0
  else 0

variable {d key}

/-- The last two tests of the checker, on a sorted list. -/
theorem prod_sorted (inj : key.Injective) (f : Fin (2 ^ d) → Msg) (sorted : Monotone fun x => key (addr (f x))) :
    (∏ x : Fin (2 ^ d),
      if ∀ l : Fin (masks d).length,
          addr (f (partner (masks d)[l] x)) = addr (f x) → val (f (partner (masks d)[l] x)) = val (f x) then
        if ∃ l : Fin (masks d).length, x.1.testBit (masks d)[l].log2 ∧ addr (f (partner (masks d)[l] x)) = addr (f x)
        then (Fintype.card Val : ℝ) else 1
      else 0) =
    (Fintype.card Val : ℝ) ^ 2 ^ d * (unif (Addr → Val)).pr fun z => ∀ x, z (addr (f x)) = val (f x) := by
  have earlier (l : Fin (masks d).length) := partner_lt_iff (m := (masks d)[l]) (List.getElem_mem _)
  -- An address is repeated if and only if the position just before has it too.
  have repeated (x : Fin (2 ^ d)) : (∃ y < x, addr (f y) = addr (f x)) ↔
      ∃ l : Fin (masks d).length, x.1.testBit (masks d)[l].log2 ∧ addr (f (partner (masks d)[l] x)) = addr (f x) := by
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun ⟨l, set, e⟩ => ⟨_, (earlier l x).2 set, e⟩⟩
    obtain ⟨l, before⟩ : ∃ l : Fin (masks d).length, (partner (masks d)[l] x : ℕ) + 1 = x := by
      obtain ⟨x', hx⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hy)
      obtain ⟨m, mem, before⟩ := exists_mask (hx ▸ x.2)
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem mem
      exact ⟨⟨l, hl⟩, by rw [Fin.getElem_fin, val_partner (lt_of_mem_masks _ mem), hx, before]⟩
    refine ⟨l, (earlier l x).1 (by omega), inj (le_antisymm (sorted (by omega)) ?_)⟩
    exact (congrArg key e).ge.trans (sorted (by omega))
  rw [Fintype.prod_ite_zero]
  split_ifs with pass
  · rw [pr_agree (fun x => addr (f x)) (fun x => val (f x)) fun x h => ?_]
    · exact prod_congr rfl fun x _ => if_congr (repeated x).symm rfl rfl
    · obtain ⟨l, set, e⟩ := (repeated x).1 h
      exact ⟨_, (earlier l x).2 set, e, pass x l e⟩
  · have (z : Addr → Val) : ¬∀ x, z (addr (f x)) = val (f x) := fun H => pass fun x l e => by rw [← H x, ← H, e]
    simp only [this, Law.pr_eq, ite_false, Law.ex_const, mul_zero]

/-- **The checker computes the probability that a random memory agrees with all messages.** -/
theorem sum_checker [Fintype Msg] [DecidableEq Msg] (inj : key.Injective) (G : (Fin (2 ^ d) → Msg) → ℝ) :
    ∑ u : Fin (2 ^ d) → History d Msg, G (u · 0) *
      ∏ x : Fin (2 ^ d), (checker d addr val key (Nat.testBit x) (u x) fun l => u (partner (masks d)[l] x) : ℝ) =
    ∑ m, G m * ((Fintype.card Val : ℝ) ^ 2 ^ d * (unif (Addr → Val)).pr fun z => ∀ x, z (addr (m x)) = val (m x)) := by
  let stage (m : Fin (2 ^ d) → Msg) (l : ℕ) := ((masks d).take l).foldl (fun f mask => layer (key ∘ addr) mask f) m
  have next (m) (l : Fin (masks d).length) (x : Fin (2 ^ d)) : stage m (l + 1) x =
      select (key ∘ addr) (x.1.testBit (masks d)[l].log2) (stage m l x) (stage m l (partner (masks d)[l] x)) := by
    simp only [stage, List.take_succ_eq_append_getElem l.2, List.foldl_append]
    exact layer_eq_select (List.getElem_mem _) ..
  refine (Fintype.sum_of_injective (fun m (x : Fin (2 ^ d)) (l : Fin _) => stage m l x)
    (fun m m' e => funext fun x => congrFun₂ e x 0) _ _ (fun u hu => ?_) fun m => ?_).symm
  · -- A history that is not a run of the sorting network fails the first test somewhere.
    by_contra ne
    refine hu ⟨(u · 0), ?_⟩
    suffices ∀ l x, stage (u · 0) (Fin.val l) x = u x l from funext₂ fun x l => this l x
    intro l
    induction l using Fin.induction with intro x
    | zero => rfl
    | succ l ih =>
      by_contra wrong
      refine ne (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ x) ?_))
      rw [checker, ite_eq_right fun H => wrong ?_, Int.cast_zero]
      rw [H l, ← ih, ← ih]
      exact next (u · 0) l x
  · -- A true run ends with the same messages, sorted.
    have last : stage m (masks d).length = sort (key ∘ addr) m := by simp [stage, sort, Nat.clog_pow]
    obtain ⟨σ, perm⟩ := sort_perm (key ∘ addr) m
    have same (z : Addr → Val) : (∀ x, z (addr (m x)) = val (m x)) ↔
        ∀ x, z (addr (sort (key ∘ addr) m x)) = val (sort (key ∘ addr) m x) := perm ▸ σ.surjective.forall
    rw [Law.pr_congr _ same, ← prod_sorted addr val inj _ (sort_monotone (key ∘ addr) m), ← last]
    refine congrArg (G m * ·) (prod_congr rfl fun x _ => ?_)
    dsimp only [checker, Fin.val_succ, Fin.val_castSucc]
    rw [ite_eq_left fun l => next m l x]
    simp only [Fin.val_last, Int.cast_ite, Int.cast_natCast, Int.cast_one, Int.cast_zero]

end ThresholdCircuits.Sorting
