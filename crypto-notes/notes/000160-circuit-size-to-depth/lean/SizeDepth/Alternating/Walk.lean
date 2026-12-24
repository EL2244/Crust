import SizeDepth.Alternating.Play
import SizeDepth.Uniform.Descriptor
import Shared.Complexity.Timed.Counting

/-!
# The formula as a game

The first player claims a value for a node. She backs her claim with claims about its two children, and the second player
picks one to dispute. A false claim cannot be backed by two true ones, so a lie can be followed down to a leaf, where the
referee sees it. These are the rules in the proof of the paper's Lemma 8.5.
-/

noncomputable section

namespace SizeDepth

open Complexity Timed Function Play

variable {ν α : Type}

/-- The finite part of the label of a node. A leaf that is not constant reads the input (`none`) or a summation variable. -/
inductive NodeKind (ν : Type)
  | const (b : Bool) | read (n : Option ν) | add | mul | sum (n : ν)
deriving DecidableEq, Fintype

/-- The kind of the root. -/
def Expr.kind : Expr ν (Binary ℕ) → NodeKind ν
  | const b => .const b
  | var _ => .read none
  | guess n _ => .read (some n)
  | add _ _ => .add
  | mul _ _ => .mul
  | sum n _ _ => .sum n

/-- The number in the label of the root: the position of the bit that is read, or the length of the summation variable. -/
def Expr.number : Expr ν (Binary ℕ) → ℕ
  | var i => i.val
  | guess _ j | sum _ j _ => j
  | _ => 0

/-- The machines with which the referee finds its way among the nodes `α` of a formula. -/
structure Navigator (ν α : Type) [DecidableEq ν] where
  expr : α → Expr ν (Binary ℕ)
  child : α → Bool → α
  (name digits : α → List Bool)
  time : α → ℕ
  expr_child : ∀ a side, expr (child a side) = (expr a).child side
  time_child : ∀ a side, time (child a side) = time a
  ofDigits_digits : ∀ a, ofDigits (digits a) = (expr a).number
  length_name : ∀ a, (name a).length ≤ time a
  length_digits : ∀ a, (digits a).length ≤ time a
  testKind : ∀ kind, InTime name (fun a => [(expr a).kind = kind]) time
  findChild : ∀ side, InTime name (fun a => name (child a side)) time
  findDigits : InTime name digits time

namespace Game

/-- The referee keeps the name of the current node, a work stack, the input, and the summation variables. -/
inductive Stack (ν : Type)
  | node | work | table (n : Option ν)
deriving DecidableEq, Fintype

/-- The game is at its start, at a node, or inside a large sum. The claim is a bit. -/
inductive Label (ν : Type)
  | start | visit (claim : Bool) | round (n : ν) (claim : Bool)
deriving Fintype

/-- The contents of the stacks. -/
def store (name work : List Bool) (τ : Option ν → List Bool) : Store (Stack ν)
  | .node => name
  | .work => work
  | .table n => τ n

/-- The sum of `g` over the strings that put `k` more bits in front of `y`. -/
def partialSum (g : List Bool → F2) : ℕ → List Bool → F2
  | 0, y => g y
  | k + 1, y => partialSum g k (false :: y) + partialSum g k (true :: y)

theorem partialSum_eq (g : List Bool → F2) (k : ℕ) (y : List Bool) :
    partialSum g k y = ∑ z : Fin k → Bool, g (List.ofFn z ++ y) := by
  induction k generalizing y with
  | zero => simp [partialSum]
  | succ k ih =>
    rw [partialSum, ih, ih, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp only [List.ofFn_succ_last, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, List.append_assoc,
      List.singleton_append]

variable [DecidableEq ν]

section
variable (name work y : List Bool) (τ : Option ν → List Bool) (n : Option ν)

@[simp] theorem update_node : update (store name work τ) .node y = store y work τ := by
  funext k; cases k <;> simp [store]
@[simp] theorem update_work : update (store name work τ) .work y = store name y τ := by
  funext k; cases k <;> simp [store]
@[simp] theorem update_table : update (store name work τ) (.table n) y = store name work (update τ n y) := by
  funext k; cases k <;> simp [store, update_apply]

/-- The total length of the input and the summation variables. -/
def size [Fintype ν] : ℕ := ∑ n, (τ n).length

theorem size_update [Fintype ν] : size (update τ n y) + (τ n).length = size τ + y.length := by
  simp only [size, apply_update fun _ => List.length]
  rw [Finset.sum_update_of_mem (Finset.mem_univ n), Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ n)]
  omega

/-- The value of a formula, when the input and the summation variables are `τ`. -/
def value (E : Expr ν (Binary ℕ)) : F2 := E.eval (fun i => ofBit (bitAt (τ none) i)) (τ ∘ some)

theorem value_sum (n : ν) (k : ℕ) (E : Expr ν (Binary ℕ)) :
    value τ (.sum n k E) = partialSum (fun y => value (update τ (some n) y) E) k [] := by
  simp [partialSum_eq, value, Expr.eval, update_comp_eq_of_injective _ (Option.some_injective ν)]

end

/-! ## The rules -/

variable (N : Navigator ν α)

theorem inTime_marks :
    InTime N.name (fun a => List.replicate (N.expr a).number true) fun a => N.time a + (N.expr a).number := by
  refine (((N.findDigits.comp .reverse).comp (inTime_unary.pull N.digits)).congr fun a => by rw [N.ofDigits_digits]).mono
    ⟨3, fun a => ?_⟩
  have := N.length_digits a
  simp only [N.ofDigits_digits]
  omega

/-- Go on to a child, with a claim about it. -/
def descend (side claim : Bool) : Play (Stack ν) (Label ν) :=
  run (.assign (N.findChild side) .node .node) (goto (.visit claim))

/-- At a sum of two terms, the first player names the value of the first term, and the second player picks a term. -/
def dispute (claim : Bool) (rest : (side claim : Bool) → Play (Stack ν) (Label ν)) : Play (Stack ν) (Label ν) :=
  choose false fun first => choose true fun side => rest side (if side then claim ^^ first else first)

/-- What happens at a node. A factor is picked by the second player if the product is claimed to be 1, and by the first if
it is claimed to be 0. For a large sum, the referee lays out one mark for each bit of the summation variable. -/
def rule (claim : Bool) : NodeKind ν → Play (Stack ν) (Label ν)
  | .const b => halt (b = claim)
  | .read n => run (.assign N.findDigits .node .work ;; .seek .work (.table n)) <|
      peek (.table n) fun bit => halt (bit.getD false = claim)
  | .add => dispute claim (descend N)
  | .mul => choose claim fun side => descend N side claim
  | .sum n => run (.assign (InTime.const (i := N.name) (T := fun _ => 0) []) .node (.table (some n)) ;;
      .assign (inTime_marks N) .node .work) (goto (.round n claim))

/-- The referee's program, where `setup` finds the name of the root. Inside a large sum the terms are halved once for each
mark, and the second player's choices spell out the summation variable. -/
def referee [Fintype ν] (setup : Prog (Stack ν)) : Label ν → Play (Stack ν) (Label ν)
  | .start => run setup (goto (.visit true))
  | .visit claim => switch N.testKind .node (rule N claim) Finset.univ.toList
  | .round n claim => peek .work fun
    | none => descend N false claim
    | some _ => dispute claim fun bit claim => run (.pop .work ;; .push (.table (some n)) bit) (goto (.round n claim))

/-! ## The first player wins exactly if her claim is true -/

variable {N} {setup : Prog (Stack ν)} {D t : ℕ} {a : α} {claim : Bool} {τ : Option ν → List Bool}

theorem decides_dispute {code} {rest : Bool → Bool → Play (Stack ν) (Label ν)} {s} (v : Bool → F2)
    (h : ∀ side claim, Decides code D (rest side claim) s (t + 4) (v side = ofBit claim)) :
    Decides code D (dispute claim rest) s t (v false + v true = ofBit claim) := by
  have backed : ∀ (x y : F2) (claim : Bool),
      (∃ first, x = ofBit first ∧ y = ofBit (claim ^^ first)) ↔ x + y = ofBit claim := by decide
  exact .choose (fun first => .choose (fun side => h _ _) Bool.forall_bool) (backed (v false) (v true) claim)

variable [Fintype ν]

theorem decides_descend {side P}
    (h : ∀ t' ≤ t + 2 * N.time a + 4,
      Decides (referee N setup) D (referee N setup (.visit claim)) (store (N.name (N.child a side)) [] τ) t' P) :
    Decides (referee N setup) D (descend N side claim) (store (N.name a) [] τ) t P := by
  refine .run <| .assign a rfl <| .goto ?_
  have := N.length_name a
  rw [update_node]
  exact h _ (by rw [store]; omega)

/-- Inside a large sum, each bit takes constant time. -/
theorem decides_round {n : ν} {g : List Bool → F2} {name y : List Bool} {k : ℕ}
    (h : ∀ z claim, z.length = y.length + k → ∀ t' ≤ t + 11 * k + 2,
      Decides (referee N setup) D (descend N false claim) (store name [] (update τ (some n) z)) t' (g z = ofBit claim)) :
    Decides (referee N setup) D (referee N setup (.round n claim))
      (store name (List.replicate k true) (update τ (some n) y)) t (partialSum g k y = ofBit claim) := by
  induction k generalizing y claim t with
  | zero => exact .peek (h y claim rfl _ le_rfl)
  | succ k ih =>
    refine .peek <| decides_dispute (fun bit => partialSum g k (bit :: y)) fun bit claim =>
      .run <| .seq <| .pop <| .push <| .goto ?_
    simp only [update_work, update_table, store, update_self, update_idem]
    exact ih fun z claim len t' le => h z claim (by simp [len]; omega) t' (by omega)

/-- **The game at a node.** If the referee's work at one node is at most `s`, the game takes time proportional to the cost of
the formula, together with the time for the one bit that is read at the end. -/
theorem decides_visit {s : ℕ} (E : Expr ν (Binary ℕ)) (ha : N.expr a = E)
    (work : Fintype.card (NodeKind ν) * (N.time a + 6) + N.time a < s) (time : t + 20 * (E.cost s + s) + 6 * size τ ≤ D) :
    Decides (referee N setup) D (referee N setup (.visit claim)) (store (N.name a) [] τ) t (value τ E = ofBit claim) := by
  have same (b claim : Bool) : decide (b = claim) ↔ (ofBit b : F2) = ofBit claim := by revert b claim; decide
  have read {a t claim τ} (n : Option ν) (time : t + 11 * N.time a + 5 + 6 * size τ ≤ D) :
      Decides (referee N setup) D (rule N claim (.read n)) (store (N.name a) [] τ) t
        ((ofBit ((τ n).getD (N.expr a).number false) : F2) = ofBit claim) := by
    refine .run <| .seq <| .assign a rfl <| (ends_seek (index := Stack.work) (k := .table n) nofun _ _).mono
      fun s' t' ⟨bit, le⟩ => .peek (.halt ?_ ?_)
    · have := N.length_digits a
      have := size_update [] τ n
      simp only [update_work, store, List.length_nil] at *
      omega
    · simp only [bit, update_work, store, N.ofDigits_digits, same, List.getD_eq_getElem?_getD]
  induction E generalizing a t claim τ <;> refine .switch a rfl (by simp) fun t₁ le₁ => ?_ <;>
    simp only [Expr.cost, Finset.length_toList, Finset.card_univ] at time le₁ <;> rw [ha]
  case const b => exact .halt (by omega) (same ..)
  case var i => have := read (a := a) (t := t₁) (claim := claim) (τ := τ) none (by omega); rwa [ha] at this
  case guess n j => have := read (a := a) (t := t₁) (claim := claim) (τ := τ) (some n) (by omega); rwa [ha] at this
  case add E F ihE ihF =>
    refine decides_dispute (fun side => value τ (if side then F else E)) fun side claim => decides_descend fun t₂ le₂ => ?_
    cases side
    · exact ihE (by rw [N.expr_child, ha]; rfl) (by rwa [N.time_child]) (by omega)
    · exact ihF (by rw [N.expr_child, ha]; rfl) (by rwa [N.time_child]) (by omega)
  case mul E F ihE ihF =>
    refine .choose (P' := fun side => cond side (value τ F) (value τ E) = ofBit claim)
      (fun side => decides_descend fun t₂ le₂ => ?_) ?_
    · cases side
      · exact ihE (by rw [N.expr_child, ha]; rfl) (by rwa [N.time_child]) (by omega)
      · exact ihF (by rw [N.expr_child, ha]; rfl) (by rwa [N.time_child]) (by omega)
    · have product : ∀ (x y : F2) (claim : Bool), (if claim then ∀ side, cond side y x = ofBit claim
          else ∃ side, cond side y x = ofBit claim) ↔ x * y = ofBit claim := by decide
      exact product ..
  case sum n k E ih =>
    have cleared := size_update [] τ (some n)
    refine .run <| .seq <| .assign a rfl <| .assign a (by simp [store]) <| .goto ?_
    simp only [update_table, update_work, ha, value_sum, Expr.number, store, List.length_nil] at cleared ⊢
    refine decides_round fun z claim len t₂ le₂ => decides_descend fun t₃ le₃ => ?_
    have := size_update z τ (some n)
    exact ih (by rw [N.expr_child, ha]; rfl) (by rwa [N.time_child]) (by rw [List.length_nil] at len; omega)

end Game

end SizeDepth
