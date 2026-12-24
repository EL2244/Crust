import AnyHardCode.Calculus.Gates

/-! # Adding shares: `A ∨ … ∨ A ⊢ A`

Bob holds one line twice, with values that add up to `u`. He sends two writings whose values differ by `u`, and Alice
returns the one that her bit selects. Repeating this halves the number of shares each time. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι κ : Type} [Fintype ι] [Coded ι] [Fintype κ] [Coded κ]

/-- The round for `A ∨ A ⊢ A`. -/
def Round.add (A : Line F) : Round F where
  premise := ⋁ _ : Bool, A
  conclusion := A
  Memo := F
  Request := A.Data × A.Data
  Reply := A.Data
  ask u := (unif F).bind fun c => ((A.write c).prod (A.write (c + u))).map fun q => (c, q)
  relay d := (unif F).bind fun r => (A.rewrite (-1) r (part d false)).prod (A.rewrite 1 (r + inClear d) (part d true))
  reply s ρ q := A.rewrite 1 ρ (if s then q.2 else q.1)
  read c r := A.rewrite 1 (-c) r
  relay_eq {u d} h := by
    obtain ⟨c, sum, holds⟩ := holds_parts h
    rw [Gate.shares_any, Fintype.sum_bool] at sum
    conv_rhs => rw [← law_add_left (-c false)]
    simp only [A.rewrite_eq (holds _), law_bind, Law.bind_map, Law.map_map, Law.map_id]
    exact Law.bind_congr _ fun r => by congr 2; ring; linear_combination sum
  hide {u _ _} h ρ := by
    simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_prod, Prod.mk.injEq] at h
    obtain ⟨c, -, q, ⟨first, second⟩, -, rfl⟩ := h
    simp only [ite_true, Bool.false_eq_true, ite_false, A.rewrite_eq first, A.rewrite_eq second]
    exact congrArg _ (by ring)
  hold {u _ _} h ρ r hr d hd := by
    simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_prod, Prod.mk.injEq] at h
    obtain ⟨c, -, q, ⟨first, -⟩, rfl, rfl⟩ := h
    exact (Line.Holds.rewrite first hr rfl).rewrite hd

efficient Round.add by constructor <;> by_parts

/-- An input whose share determines the secret follows from the gate. -/
@[efficient] def getInput (Ξ : Gate F ι) (A : ι → Line F) (i : ι) (k : F) (secret : ∀ s c, Ξ.Shares s c → k * c i = s) :
    gate Ξ A ⊢ A i :=
  .convert _ _ (fun d => (A i).rewrite k (inClear d) (part d i)) fun v d h d' mem => by
    obtain ⟨c, shares, holds⟩ := holds_parts h
    exact (holds i).rewrite mem (by linear_combination secret _ _ shares)

/-- The copies are arranged in pairs, and the places left over get the value 0. -/
def inPairs (A : Line F) (φ : ι → κ × Bool) (injective : Function.Injective φ) : (⋁ _ : ι, A) ⊢ ⋁ (_ : κ) (_ : Bool), A :=
  .convert _ _ (fun d => (A.write 0).map fun zero => join _ _ (inClear d) fun k => join _ _ 0 fun b =>
    Function.extend (γ := A.Data) φ (fun i => part d i) (fun _ => zero) (k, b)) fun v d h _ mem => by
    obtain ⟨c, sum, holds⟩ := holds_parts h
    obtain ⟨zero, isZero, rfl⟩ := Law.mem_support_map.1 mem
    refine holds_join (c := fun k => ∑ b, φ.extend c 0 (k, b)) (Gate.shares_any.2 ?_) fun k =>
      holds_join (Gate.shares_any.2 (sub_zero _).symm) fun b => ?_
    · rw [← Fintype.sum_prod_type, ← Gate.shares_any.1 sum]
      simpa using sum_extend_mul injective c 1
    · by_cases used : ∃ i, φ i = (k, b)
      · obtain ⟨i, place⟩ := used
        simpa [← place, injective.extend_apply] using holds i
      · simpa [used] using isZero

efficient inPairs by
  polytime
  exact .app _ _ (.extend (by polytime) (fun _ => injective _) (by polytime) (by polytime)) (by polytime)

/-- Adding the shares in pairs. -/
@[efficient] def addPairs (A : Line F) (φ : ι → κ × Bool) (injective : Function.Injective φ) : (⋁ _ : ι, A) ⊢ ⋁ _ : κ, A :=
  inPairs A φ injective ≫ inGate _ fun _ => .ofRound (.add A) rfl rfl

/-- Halving the number of shares. -/
@[efficient] def halve (A : Line F) (m m' : ℕ) (half : m / 2 = m') : (⋁ _ : Fin (m + 1), A) ⊢ ⋁ _ : Fin (m' + 1), A :=
  addPairs A (fun i : Fin (m + 1) => ((⟨i.1 / 2, by omega⟩ : Fin (m' + 1)), decide (i.1 % 2 = 0))) fun i j h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at h
    omega

theorem idxOf_allOf_injective [DecidableEq ι] : Function.Injective fun i : ι => (allOf ι).idxOf i := fun i _ =>
  (List.idxOf_inj (mem_allOf i)).1

theorem idxOf_allOf_lt [DecidableEq ι] (i : ι) : (allOf ι).idxOf i < Fintype.card ι := by
  simpa using List.idxOf_lt_length_of_mem (mem_allOf i)

open Classical in
/-- Numbering the shares. -/
@[efficient] def number (ι : Type) [Fintype ι] [Coded ι] (A : Line F) (m : ℕ) (count : Fintype.card ι = m) :
    (⋁ _ : ι, A) ⊢ ⋁ _ : Fin (m + 1), A :=
  addPairs A (fun i : ι => ((⟨(allOf ι).idxOf i, by grind [idxOf_allOf_lt i]⟩ : Fin (m + 1)), true)) fun _ _ same =>
    idxOf_allOf_injective congr(($same).1.1)

/-- **The rule for sums**, in a logarithmic number of rounds. -/
@[efficient] def contract (ι : Type) [Fintype ι] [Coded ι] (A : Line F) : (⋁ _ : ι, A) ⊢ A :=
  number ι A (Fintype.card ι / 2 ^ 0) (by simp) ≫
  .iterate (fun k => ⋁ _ : Fin (Fintype.card ι / 2 ^ k + 1), A) (Nat.log 2 (Fintype.card ι) + 1)
    (fun k => halve A _ _ (by rw [Nat.div_div_eq_div_mul, pow_succ])) ≫
  getInput _ (fun _ => A) ⟨0, Nat.succ_pos _⟩ 1 fun s c sum => by
    have := Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two (Fintype.card ι))
    rw [one_mul, ← Gate.shares_any.1 sum]
    exact (Fintype.sum_eq_single _ fun i h => by grind).symm

end AnyHardCode
