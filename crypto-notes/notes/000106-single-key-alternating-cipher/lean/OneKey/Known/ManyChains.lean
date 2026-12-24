import OneKey.Statements
import OneKey.Game.HCoefficient

/-!
# More chains than keys

Query `E`, `P₁`, `P₂⁻¹` and `P₃` on a subspace with `q` elements. For a key in the subspace, the first link and the third are
automatic. So each of these `q` keys has `q` left halves and `q` right halves, and each pair joins with probability `1 / N`.
-/

namespace OneKey
open Cryptography Equiv Finset

namespace Known

variable {Q R : Type} {n m : ℕ}

/-- Ask a fixed list of queries. -/
def askAll : List Q → QueryAlg Q R Bool
  | [] => .ret true
  | q :: l => .ask q fun _ => askAll l

theorem asked_askAll (O : Q → R) : ∀ l : List Q, (askAll l).asked O = l
  | [] => rfl
  | q :: l => congrArg (q :: ·) (asked_askAll O l)

theorem costsAtMost_askAll (cost : Q → ℕ) : ∀ l : List Q, (askAll (R := R) l).CostsAtMost cost (l.map cost).sum
  | [] => trivial
  | q :: l => ⟨by simp, fun _ => by simpa using costsAtMost_askAll cost l⟩

-- The subspace is the range of `pad`.
variable (pad : Block m →+ Block n)

/-- Query each of the four permutations on the whole subspace, the second round backward and the others forward. -/
noncomputable def onSubspace : QueryAlg (Query (Fin 3) (Block n)) (Block n) Bool :=
  askAll (univ.toList.map fun a : Option (Fin 3) × Block m => (a.1, decide (a.1 ≠ some 1), pad a.2))

theorem isDistinguisher_onSubspace : IsDistinguisher (2 ^ m) (2 ^ m) (onSubspace pad) := by
  have within : Within (onSubspace pad) fun _ => 2 ^ m := fun i => (costsAtMost_askAll _ _).mono (by
    rw [List.map_map, sum_map_toList, Fintype.sum_prod_type, sum_comm]
    simp)
  exact Option.forall.1 within

/-- If the left half at `x` meets the right half at `v`, they make a chain. -/
theorem mem_chainsFor_onSubspace (ω : World (Option (Fin 3)) (Block n)) {K x v : Block m}
    (join : ω (some 1) (pad K + ω (some 0) (pad K + pad x)) = pad v) :
    ![pad x, ω (some 0) (pad K + pad x), pad v, ω (some 2) (pad K + pad v)] ∈
      chainsFor (onSubspace pad) ω.answers (pad K) := by
  have asked (i : Option (Fin 3)) (a : Block m) : (i, decide (i ≠ some 1), pad a) ∈ (onSubspace pad).asked ω.answers := by
    rw [onSubspace, asked_askAll]
    exact List.mem_map.2 ⟨(i, a), mem_toList.2 (mem_univ _), rfl⟩
  have shifted (i : Option (Fin 3)) (a : Block m) := map_add pad K a ▸ asked i (K + a)
  simp only [chainsFor, mem_filter, mem_univ, true_and]
  exact ⟨⟨_, .inl ⟨asked none x, rfl⟩⟩, fun
    | 0 => .inl ⟨shifted (some 0) x, rfl⟩
    | 1 => .inr ⟨asked (some 1) v, (symm_apply_eq (ω (some 1))).2 join.symm⟩
    | 2 => .inl ⟨shifted (some 2) v, rfl⟩⟩

/-- There are `q³` pairs of halves with the same key. -/
theorem many_chains_onSubspace (injective : Function.Injective pad) :
    (2 ^ m) ^ 3 / 2 ^ n ≤ idealWorld.ex fun O => ∑ K, (#(chainsFor (onSubspace pad) O K) : ℝ) := by
  let Joins (t : Block m × Block m × Block m) (ω : World (Option (Fin 3)) (Block n)) : Prop :=
    ω (some 1) (pad t.1 + ω (some 0) (pad t.1 + pad t.2.1)) = pad t.2.2
  have luck (t) : (unif _).pr (Joins t) = 1 / 2 ^ n := by
    have one (u v : Block n) : ((unif (Perm (Block n))).pr fun π => π u = v) = 1 / 2 ^ n :=
      (congrArg (·.pr (· = v)) (law_perm_apply u)).trans ((pr_unif_eq v).trans (by simp))
    rw [unif_pi, Law.pr_pi_update _ (some 1)]
    simp only [Joins, Function.update_self, Function.update_of_ne (by decide : some (0 : Fin 3) ≠ some 1), one, Law.ex_const]
  rw [ex_idealWorld]
  calc ((2 ^ m) ^ 3 / 2 ^ n : ℝ) = (unif _).ex fun ω => #{t | Joins t ω} := by
        rw [Law.ex_card_filter _ univ Joins]
        simp only [luck, sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := Law.ex_mono _ fun ω => by
        rw [← Nat.cast_sum, Nat.cast_le, ← card_sigma]
        refine card_le_card_of_injOn (fun t => ⟨pad t.1, ![pad t.2.1, ω (some 0) (pad t.1 + pad t.2.1), pad t.2.2,
            ω (some 2) (pad t.1 + pad t.2.2)]⟩)
          (fun t ht => mem_sigma.2 ⟨mem_univ _, mem_chainsFor_onSubspace pad ω (mem_filter.1 ht).2⟩) fun t _ t' _ eq => ?_
        exact Prod.ext (injective (congrArg (·.1) eq))
          (Prod.ext (injective (congrArg (·.2 0) eq)) (injective (congrArg (·.2 2) eq)))

/-- A key outside the subspace does not even have a left half. -/
theorem few_keys_onSubspace (O : Query (Fin 3) (Block n) → Block n) :
    #{K | (chainsFor (onSubspace pad) O K).Nonempty} ≤ 2 ^ m := by
  have inside {i u v} (forward : i ≠ some 1) (h : Learns (onSubspace pad) O i u v) : ∃ a : Block m, pad a = u := by
    simp only [Learns, onSubspace, asked_askAll, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨⟨a, -, -, -, eq⟩, -⟩ | ⟨⟨a, -, same, backward, -⟩, -⟩ := h
    exacts [⟨a.2, eq⟩, (of_decide_eq_false backward (same ▸ forward)).elim]
  refine le_trans (card_le_card fun K hK => mem_image.2 ?_)
    ((card_image_le (s := univ) (f := pad)).trans (by simp))
  obtain ⟨v, hv⟩ := (mem_filter.1 hK).2
  simp only [chainsFor, mem_filter, mem_univ, true_and] at hv
  obtain ⟨x, text⟩ := hv.1.elim fun _ => inside (by decide)
  obtain ⟨u, input : _ = K + v 0⟩ := inside (by decide) (hv.2 0)
  exact ⟨u - x, mem_univ _, by rw [map_sub, input, text, add_sub_cancel_right]⟩

end Known

open Known in
theorem more_chains_than_keys : MoreChainsThanKeys := fun _ _ le =>
  ⟨onSubspace (Function.ExtendByZero.hom _ (Fin.castLE le)), isDistinguisher_onSubspace _,
    many_chains_onSubspace _ (Function.extend_injective (Fin.castLE_injective le) _), few_keys_onSubspace _⟩

end OneKey
