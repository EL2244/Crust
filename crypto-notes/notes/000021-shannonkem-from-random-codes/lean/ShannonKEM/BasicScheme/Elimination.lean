import ShannonKEM.Background.Circuits.Elimination
import ShannonKEM.BasicScheme.OneInstance
import ShannonKEM.Bridge.Means
/-!
# Gaussian elimination

A trial turns `k` columns into unit vectors, from the last to the first. For the column `b` with number
`a`, it finds a linear form that is 1 on `b` and on the unit vector `a`, and 0 on the unit vectors already
made. Adding that form times the sum of the two vectors exchanges them. This fails only if the columns
are dependent.

At the end the solver also solves one linear system, on the columns that it has kept.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Classical Sum Bridge
open Solver (combine combine_apply combine_add combine_single map_combine)
variable {k : ℕ} {X ρ ν : Type} [Fintype ρ] [Fintype ν]

/-- The rows, other than `a`, that have no pivot yet. -/
private def Free (a : Fin k) : Fin k ⊕ ρ → Prop := Sum.elim (· < a) fun _ => True

/-- The linear form: row `a`, plus the first free row in which `b` is 1 if it is 0 in row `a`. -/
def pivot (a : Fin k) (b : Bits (Fin k ⊕ ρ)) : Bits (Fin k ⊕ ρ) := fun i =>
  if i = inl a then 1
  else if Free a i then (1 + b (inl a)) * sel (fun i => if Free a i then b i else 0) i else 0

def exchange : ShannonKEM.Step (Fin k) (Fin k ⊕ ρ) (Fin k ⊕ ρ) where
  η _ := id
  φ := pivot
  c a b i := (b ⬝ᵥ pivot a b) * (b i + unit (inl a) i)

private theorem exchange_apply (a : Fin k) (b x : Bits (Fin k ⊕ ρ)) : exchange.T a b x =
    fun i => x i + (x ⬝ᵥ pivot a b) * ((b ⬝ᵥ pivot a b) * (b i + unit (inl a) i)) := rfl

private theorem exchange_twice (a : Fin k) (b x : Bits (Fin k ⊕ ρ)) :
    exchange.T a b (exchange.T a b x) = x := by
  funext i
  simp only [exchange_apply, dot_add, dot_smul, dot_unit, show pivot a b (inl a) = 1 from ite_eq_left rfl]
  exact (by decide : ∀ x p q c : Bit, x + p * (q * c) + (p + p * (q * (q + 1))) * (q * c) = x) _ _ _ _

private theorem pivot_found {a : Fin k} {b : Bits (Fin k ⊕ ρ)} {j} (free : j = inl a ∨ Free a j)
    (one : b j ≠ 0) : b ⬝ᵥ pivot a b = 1 := by
  rcases Solver.bit_cases (b (inl a)) with own | own
  · have free := free.resolve_left fun h => one (h ▸ own)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (sel_spec (fun i => if Free a i then b i else 0) j (by rwa [ite_eq_left free]))
    by_cases same : i = inl a <;> by_cases h : Free a i <;> simp [pivot, same, h, own, mul_comm]
  · have : pivot a b = unit (inl a) := funext fun i => by
      by_cases same : i = inl a <;> simp [pivot, unit, same, own, show (1 + 1 : Bit) = 0 from rfl]
    rw [this, dotProduct_comm, dot_unit, own]

/-- The row operations for the columns in the list `l`. -/
def reduce (P : Fin k → Bits (Fin k ⊕ ρ)) (l : List (Fin k)) : Bits (Fin k ⊕ ρ) →+ Bits (Fin k ⊕ ρ) :=
  .mk' (exchange.G P l) fun x y => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      funext i
      simp only [ShannonKEM.Step.G, ih, exchange_apply, add_dotProduct, Pi.add_apply]
      ring

private theorem reduce_cons (P : Fin k → Bits (Fin k ⊕ ρ)) (a l x) :
    reduce P (a :: l) x = exchange.T a (reduce P l (P a)) (reduce P l x) := rfl

theorem reduce_injective (P : Fin k → Bits (Fin k ⊕ ρ)) : ∀ l, Function.Injective (reduce P l)
  | [] => fun _ _ => id
  | a :: l => fun x y h => reduce_injective P l (by
    simpa only [reduce_cons, exchange_twice] using congrArg (exchange.T a (reduce P l (P a))) h)

private theorem map_of_units {P : Fin k → Bits (Fin k ⊕ ρ)} {g : Bits (Fin k ⊕ ρ) →+ Bits (Fin k ⊕ ρ)}
    (u : Bits (Fin k)) (h : ∀ a, u a = 1 → g (P a) = unit (inl a)) :
    g (combine u P) = u ⧺ (0 : Bits ρ) := by
  have : g (combine u P) = combine u fun a => unit (inl a) := by
    rw [map_combine]
    exact Finset.sum_congr rfl fun a _ => by by_cases one : u a = 1 <;> simp [one, h a]
  funext i
  rw [this, combine_apply]
  rcases i with b | r
  · exact Eq.trans (congrArg (· ⬝ᵥ u) (funext fun a => by simp [unit, eq_comm])) (dot_unit b u)
  · exact (dotProduct_comm _ _).trans (dot_zero fun a => by simp [unit])

theorem reduce_units {P : Fin k → Bits (Fin k ⊕ ρ)} (independent : Independent P (· ∈ Finset.univ))
    (l : List (Fin k)) (sorted : l.Pairwise (· < ·)) (last : ∀ a ∈ l, ∀ b, a < b → b ∈ l) :
    ∀ a ∈ l, reduce P l (P a) = unit (inl a) := by
  induction l with
  | nil => nofun
  | cons a l ih =>
    obtain ⟨first, sorted⟩ := List.pairwise_cons.1 sorted
    have later (b) (h : a < b) : b ∈ l :=
      (List.mem_cons.1 (last a List.mem_cons_self b h)).resolve_left h.ne'
    replace ih := ih sorted fun c hc b h => later b ((first c hc).trans h)
    -- Without a pivot, column `a` would be a sum of the later ones.
    have found : reduce P l (P a) ⬝ᵥ (pivot a (reduce P l (P a))) = 1 := by
      by_contra none
      have zero (j) (free) : reduce P l (P a) j = 0 :=
        not_not.1 fun one => none (pivot_found (j := j) free one)
      let u := reduce P l (P a) ∘ inl
      have same : combine u P = P a := reduce_injective P l <| by
        rw [map_of_units u fun b one => ih b (later b (lt_of_not_ge fun le =>
          absurd ((zero (inl b) (le.eq_or_lt.imp_left (congrArg inl))).symm.trans one) (by decide)))]
        funext i; cases i
        exacts [rfl, (zero (inr _) (.inr trivial)).symm]
      have := congrFun (independent (u + Pi.single a 1) (fun _ _ => Finset.mem_univ _)
        (by rw [combine_add, combine_single, same, ZModModule.add_self])) a
      simp [u, zero (inl a) (.inl rfl)] at this
    intro b hb
    funext i
    rw [reduce_cons, exchange_apply]
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [found]; exact (by decide : ∀ x y : Bit, x + 1 * (1 * (x + y)) = y) _ _
    · have lt := first b hb
      rw [ih b hb, dot_unit, show pivot a _ (inl b) = 0 by simp [pivot, Free, lt.ne', not_lt.2 lt.le]]
      ring

variable (k ρ) in
def elimination : Solver.Elimination (Fin k) ρ where
  apply P := reduce P (List.finRange k)
  injective P := reduce_injective P _
  fail := 1 / 2 ^ Fintype.card ρ
  works := by
    refine le_trans ((unif _).pr_mono fun P fails independent => fails fun u => map_of_units u fun a _ =>
      reduce_units independent _ (List.pairwise_lt_finRange k) (by simp) a (by simp))
      ((pr_dependent Finset.univ).trans_eq ?_)
    rw [Fintype.card_sum, Finset.card_univ, pow_add]
    field_simp

theorem exchange_cost (V : Wires X) (a : Fin k) (b : X → Bits (Fin k ⊕ ρ)) (has : HasV V b) :
    let r := Nat.card (Fin k ⊕ ρ)
    Cost (r * (r * 2 + 1) + r * (r * 2 + 2)) V
      (both (vec fun x => exchange.φ a (b x)) (vec fun x => exchange.c a (b x))) := by
  have masked : HasV V fun x i => if Free a i then b x i else 0 := fun i => by
    dsimp only; split_ifs; exacts [has i, Has.const 0]
  have form : Cost _ V (vec fun x => pivot a (b x)) := Cost.vec (n := Nat.card (Fin k ⊕ ρ) * 2 + 1) fun i => by
    unfold pivot; split_ifs
    exacts [(Has.const 1).c1, C1.op (m := 0) (fun s own => (1 + own) * s) (sel_cost masked i) (has _).c1,
      (Has.const 0).c1]
  refine form.bind fun V' up new => Cost.le (Cost.both (n := 0) (.done new) (Cost.vec fun i =>
    C1.op (m := 1) (· * ·) (C1.dot (fun j => up (has j)) (hasV new))
      (Has.op (· + ·) (up (has i)) (Has.const (unit (inl a) i))))) (Nat.zero_add _).le

/-! ## The linear system -/

/-- The syndrome, and each kept column above the unit vector that names it. -/
def system (kept : ν → Prop) (H : ν → Bits ρ) (s : Bits ρ) : Option ν → Bits (ρ ⊕ ν)
  | none => s ⧺ 0
  | some j => fun i => bit (kept j) * (H j ⧺ fun l => unit l j) i

/-- Once elimination has cleared the syndrome, the rows below it name the columns that were used. -/
def solve (kept : ν → Prop) (H : ν → Bits ρ) (s : Bits ρ) : Bits ν := fun j =>
  slv.G (system kept H s ∘ some) (elements ν) (system kept H s none) (inr j)

theorem solve_eq {kept : ν → Prop} {H : ν → Bits ρ} {e : Bits ν} (inside : ∀ j, e j = 1 → kept j)
    (independent : Independent H kept) : solve kept H (combine e H) = e := by
  let on (z : Bits ν) : Bits ν := fun j => z j * bit (kept j)
  have columns (z) : comb z (system kept H (combine e H) ∘ some) = combine (on z) H ⧺ on z := by
    have turn : ∀ z b h : Bit, z * (b * h) = h * (z * b) := by decide
    funext i
    rcases i with i | l
    · exact Eq.trans (Finset.sum_congr rfl fun j _ => turn _ _ _) (combine_apply (on z) H i).symm
    · exact Eq.trans (Finset.sum_congr rfl fun j _ => turn _ _ _) (dot_unit l (on z))
  have same : on e = e := funext fun j => by
    rcases Solver.bit_cases (e j) with h | h <;> simp [on, bit, h, inside j]
  funext j
  rw [solve, slv_spec _ _ e (by rw [columns, same]; rfl) fun z zero l => ?_, columns, same]
  · exact zero_add (e j)
  rw [columns] at zero ⊢
  exact congrFun (independent (on z) (fun j h => by by_contra no; simp [on, bit, no] at h) (funext zero)) l

end ShannonKEM.KEM.Basic
