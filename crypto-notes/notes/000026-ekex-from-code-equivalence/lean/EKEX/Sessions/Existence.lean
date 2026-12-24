import EKEX.Sessions.RoundingDown
import EKEX.Sessions.HashInputs
import Shared.Complexity.Circuit.Bool

/-! # Every efficient encoding has an admissible implementation

A party has far more coins than a batch has bits. So Alice's coins can pick all eight batches, with their probabilities
rounded down, and Bob's the salts. This shows that the theorems are about something; it is not how one would write a program. -/

noncomputable section
namespace EKEX
open Complexity Function
set_option exponentiation.threshold 600

/-- Eight strings of 256 bits from a party's coins. -/
def eightStrings (coins : Coins) (l : Fin 8) : Fin 256 → Bool := (coins fun i => i.val = l.val).tag

theorem law_eightStrings : law eightStrings = unif (Fin 8 → Fin 256 → Bool) := by
  have blocks := law_restrict (Ω := Block) (e := fun (l : Fin 8) (i : Fin 574) => decide (i.val = l.val))
    fun l l' e => Fin.ext (by simpa using congrFun e ⟨l, by omega⟩)
  refine (law_comp blocks fun y l => (y l).tag).trans ((law_pi_eq_pi fun _ : Fin 8 => Block.tag).trans ?_)
  rw [Block.law_tag, unif_fun (Fin 8)]

theorem card_div_card_le {X Y : Type} [Finite X] [Finite Y] [Nontrivial Y] {c N : ℕ} (few : c ≤ 2 ^ N) (many : N + 80 ≤ Nat.card X) :
    (c : ℝ) / Nat.card (X → Y) ≤ 1 / 2 ^ 80 := by
  have enough : c * 2 ^ 80 ≤ Nat.card (X → Y) := by
    rw [Nat.card_fun]
    exact (Nat.mul_le_mul_right _ few).trans ((pow_add 2 N 80).ge.trans
      ((Nat.pow_le_pow_right two_pos many).trans (Nat.pow_le_pow_left Finite.one_lt_card _)))
  rw [div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (by positivity), one_mul]
  exact_mod_cast enough

/-- The encoding need only be faithful on the `good` batches, and the implementation completes no others. -/
theorem exists_implementation (P : Protocol) (hW : P.runs ≤ 696) {L : ℕ} (encode : P.Messages → Fin L → Bool) (short : L ≤ 2 ^ 60)
    (efficient : HasCirc encode (2 ^ 86)) (good : Batch P.Messages P.runs → Prop) (usual : (P.batch.pr fun B => ¬good B) ≤ 1 / 2 ^ 80)
    (faithful : ∀ B B', good B → good B' → encode B.messages = encode B'.messages → B.messages = B'.messages) :
    ∃ play first first_mem, (Implementation.mk L encode play first first_mem).Admissible ∧
      ∀ coins l B, (play coins).1 l = .completed B → good B := by
  classical
  let s := (P.batch.iid (Fin 8)).support.filter fun B => ∀ l, good (B l)
  have few : s.card ≤ 2 ^ (8 * (L + (P.runs + (P.runs + P.runs)))) := by
    refine (Finset.card_le_card_of_injOn (t := .univ) (fun B (x : Fin 8 × (Fin L ⊕ Fin P.runs ⊕ Fin P.runs ⊕ Fin P.runs)) =>
      Sum.elim (encode (B x.1).messages) (Sum.elim (B x.1).kept (Sum.elim (B x.1).alice (B x.1).bob)) x.2)
      (fun _ _ => Finset.mem_univ _) fun B hB B' hB' e => funext fun l => ?_).trans ?_
    · have same := faithful _ _ ((Finset.mem_filter.1 hB).2 l) ((Finset.mem_filter.1 hB').2 l) (funext fun i => congrFun e (l, .inl i))
      exact (Batch.mk.injEq ..).mpr ⟨same, funext fun i => congrFun e (l, .inr (.inl i)),
        funext fun i => congrFun e (l, .inr (.inr (.inl i))), funext fun i => congrFun e (l, .inr (.inr (.inr i)))⟩
    · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, le_refl]
  have rounding : (s.card : ℝ) / Nat.card Coins ≤ 1 / 2 ^ 80 := card_div_card_le few (by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact le_trans (by omega : _ ≤ 2 ^ 70) (Nat.pow_le_pow_right two_pos (by norm_num)))
  have unusual : (P.batch.iid (Fin 8)).pr (· ∉ s) ≤ Fintype.card (Fin 8) * (1 / 2 ^ 80) :=
    (Law.pr_mono_support _ fun B hB h => not_forall.1 fun all => h (Finset.mem_filter.2 ⟨hB, all⟩)).trans
      (Law.pr_exists_le_card_mul_const _ fun l => (Law.pr_pi_apply (fun _ : Fin 8 => P.batch) l fun B => ¬good B).trans_le usual)
  obtain ⟨f, drawn, below, stops⟩ := exists_rounded_down (P.batch.iid (Fin 8)) s Coins
  obtain ⟨joint, ⟨left, right⟩, agree⟩ := exists_coupling_below _ _ below
  let outcomes (o : Option (Fin 8 → Batch P.Messages P.runs)) (l : Fin 8) : Outcome P L :=
    o.elim (.stopped fun _ => false) fun B => .completed (B l)
  have completed {o l B} (h : outcomes o l = .completed B) : ∃ all, o = some all ∧ all l = B := by
    cases o with
    | none => cases h
    | some all => exact ⟨all, rfl, Outcome.completed.inj h⟩
  refine ⟨fun c => (outcomes (f c.1), eightStrings c.2), fun _ strings => Classical.epsilon (· ∈ strings),
    fun _ _ h => Classical.epsilon_spec h,
    ⟨short, efficient, joint.map fun x => (outcomes x.1, x.2), ?_, right, fun x hx l B h => ?_, ?_⟩, fun c l B h => ?_⟩
  · refine .of_eq ((law_pair (fun c => outcomes (f c)) eightStrings).trans ?_) (by positivity)
    rw [law_eightStrings, ← law_map f outcomes, ← left]
    simp only [Law.map_map]
  · obtain ⟨w, hw, rfl⟩ := Law.mem_support_map.1 hx
    obtain ⟨all, e, rfl⟩ := completed h
    exact congrFun (agree w hw all e) l
  · rw [← left, Law.pr_map] at stops
    rw [Fintype.card_fin, Nat.cast_ofNat] at unusual
    rw [Law.pr_map]
    refine lt_of_le_of_lt ((Law.pr_mono _ ?_).trans stops) (by linarith only [rounding, unusual])
    rintro ⟨_ | all, B⟩ ⟨l, sent, h⟩
    · rfl
    · cases h
  · obtain ⟨all, e, rfl⟩ := completed h
    exact (Finset.mem_filter.1 (drawn _ _ e)).2 l

theorem isProj_wiresOf {α : Type} [Bits α] : IsProj (wiresOf (α := α)) := .pi fun i => (IsProj.id.bit i).toBool

theorem wiresOf_injective {α : Type} [Bits α] [Faithful α] : Injective (wiresOf (α := α)) := fun x y e =>
  Faithful.inj <| funext fun i =>
    (F2.ofBool_toBool (bit i x)).symm.trans ((congrArg F2.ofBool (congrFun e i)).trans (F2.ofBool_toBool (bit i y)))

/-- In particular the messages may be sent as they are. -/
theorem exists_plain_implementation (P : Protocol) [Faithful P.Messages] (hW : P.runs ≤ 696) (short : len P.Messages ≤ 2 ^ 60) :
    ∃ (I : Implementation P) (order : Fin I.length ≃ Idx P.Messages),
      I.Admissible ∧ ∀ messages, I.encode messages = wiresOf messages ∘ order := by
  have order : Fin (len P.Messages) ≃ Idx P.Messages := (Fintype.equivFinOfCardEq card_idx).symm
  obtain ⟨play, first, mem, admissible, -⟩ := exists_implementation P hW (fun m => wiresOf m ∘ order) short
    (IsProj.pi fun i => (IsProj.id.bit (order i)).toBool).hasCirc (fun _ => True) (by simp)
    fun B B' _ _ e => wiresOf_injective (order.surjective.injective_comp_right e)
  exact ⟨⟨_, _, play, first, mem⟩, order, admissible, fun _ => rfl⟩

end EKEX
