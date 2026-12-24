import VrfRefine.Rotatable.Proof.List.Talk
import VrfRefine.Rotatable.Proof.List.Rows
/-! # The model of a shard: order, sizes and numbering -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)

theorem order_val (e : ℕ) {i : ℕ} (hi : i < 2 ^ (15 + e)) : (order e (vtx _ i)).val = rowOf i := by
  have top : rowOf i / 2 ^ 15 = i / 2 ^ 15 := by unfold rowOf rr; omega
  have high (m : ℕ) : (rowOf i).testBit (15 + m) = i.testBit (15 + m) := by
    rw [Nat.add_comm, ← Nat.testBit_div_two_pow, top, Nat.testBit_div_two_pow]
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases c : k < 15 + e
  · refine (num_testBit _ ⟨k, c⟩).trans ?_
    show i.testBit ((bitOf e).symm ⟨k, c⟩).val = _
    by_cases c' : k < 15
    · have : ((bitOf e).symm ⟨k, c⟩).val = (![8, 9, 10, 11, 12, 13, 14, 6, 7, 0, 1, 2, 3, 4, 5] (⟨k, c'⟩ : Fin 15) : Fin 15).val := by
        rw [show (⟨k, c⟩ : Fin (15 + e)) = Fin.castAdd e ⟨k, c'⟩ from rfl]; simp [bitOf, - Fin.castAdd_mk]
      rw [this, (by decide : ∀ k : Fin 15, (![8, 9, 10, 11, 12, 13, 14, 6, 7, 0, 1, 2, 3, 4, 5] k : Fin 15).val =
        if k.val < 7 then k.val + 8 else if k.val - 7 < 2 then k.val - 7 + 6 else k.val - 7 - 2),
        show rowOf i = 2 ^ 7 * (2 ^ 2 * (2 ^ 6 * (i / 2 ^ 15) + i % 2 ^ 6) + i / 2 ^ 6 % 2 ^ 2) + i / 2 ^ 8 % 2 ^ 7 by
          unfold rowOf rr; omega]
      simp only [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      split_ifs <;> first | simp [*] | omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c')
      rw [show (⟨15 + m, c⟩ : Fin (15 + e)) = Fin.natAdd 15 ⟨m, by omega⟩ from rfl, high]; simp [bitOf, - Fin.natAdd_mk]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 15 ≤ k by omega)
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (not_lt.1 c)
    rw [high, Nat.testBit_lt_two_pow (hi.trans_le this), Nat.testBit_lt_two_pow ((order e _).2.trans_le this)]
theorem rowOf_lt {e i : ℕ} (hi : i < 2 ^ (15 + e)) : rowOf i < 2 ^ (15 + e) := order_val e hi ▸ (order e _).2
theorem sum_req {X R J W M : Type} [AddCommMonoid M] {z : Size} (L : Lists K X R J W z) (f : L.Req → M) :
    ∑ k, f k = ∑ b, f (.base b) + ∑ d, f (.product d) + f .last + f .format := by
  let e : (L.NH ⊕ Fin z.top) ⊕ Bool ≃ L.Req :=
    ⟨Sum.elim (Sum.elim .base .product) fun b => cond b .last .format,
      fun | .base b => .inl (.inl b) | .product d => .inl (.inr d) | .last => .inr true | .format => .inr false,
      by rintro ((_ | _) | _ | _) <;> rfl, by rintro (_ | _ | _ | _) <;> rfl⟩
  rw [← e.sum_comp]; simp [e, add_assoc]
theorem shaped_talk {cap : ℕ} (g : Table cap) (z : Size) (h : ℕ) (l : List K) (j : ℕ) :
    Lists.Shaped (z := z) (talk g z h (msgAt z l) j).2 := by
  have (j : ℕ) (i : Fin 2) (c : (z.steps[j]?).elim 0 (·.size) ≤ i.val) : msgAt z l j i = 0 := by
    cases e : z.steps[j]? with
    | none => simp [msgAt, e]
    | some a => rw [msgAt_eq e, if_neg (by simpa [e] using c)]
  induction j with
  | zero => exact ⟨this 0, trivial⟩
  | succ j ih =>
    obtain ⟨c, t, e, n⟩ := talk_snd g (z := z) (h := h) (m := msgAt z l) j
    exact ⟨by simpa [e, n] using this (j + 1), ih⟩
variable {long : Bool} (h : Builds long)
abbrev sz (e : ℕ) : Size := ⟨15 + e, (check h).outs, (check h).top, (check h).gates, order e⟩
theorem pads_sz (e : ℕ) : pads (sz h e) = 24 * (2 * (15 + e) + 21) := by
  have (d : Fin 24) : (sz h e).lg d = 9 := by
    show Nat.clog 2 (gates (d + 1)) = 9
    rw [gates, if_pos (by omega)]; decide
  refine (sz h e).count.1.trans ((sum_congr rfl fun d _ => by rw [this d]).trans ?_)
  rw [sum_const, card_univ]; exact congrArg₂ _ (Fintype.card_fin 24) rfl
theorem keyBits_le (long : Bool) : 128 ≤ keyBits long ∧ keyBits long ≤ 136 ∧ keyBits long % 8 = 0 := by cases long <;> decide
theorem pairNo_val (b : Bool) (a : Lifted long) : (pairNo (long := long) (.inl (b, a))).val = a.val + stringBits long * b.toNat := by
  cases b <;> rfl
theorem shard_numbered {cap : ℕ} (g : Table cap) {e : ℕ} (he : e ≤ 5) : Numbered g (shard (cap := cap) h e) 1433 where
  bytes := by have := keyBits_le long; show 2 * (keyBits long + 64 + 320) % 8 = 0; omega
  short := by have := keyBits_le long; show 2 * (keyBits long + 64 + 320) ≤ _; omega
  few := (pads_sz h e).le.trans (by omega)
  count := by omega
  nq := (inferInstance : IsEmpty Empty)
  sum s sent d x χ f := by
    intro l hf
    have h0 : (shards h e).rel.high s () l .format x = 0 := if_pos (shaped_talk ..)
    refine (sum_req (shards h e) _).trans ?_
    rw [h0, mul_zero, add_zero, ← hf .last (by show 1432 < 1433; omega), show range 1433 = range (704 * 2 + 24 + 1) from rfl, sum_range_succ, sum_range_add,
      sum_range_mul, ← sum_range_reflect (n := 24), ← Fin.sum_univ_eq_sum_range (fun d => χ (704 * 2 + (24 - 1 - d)) * f _)]
    have (b : Bool) : ∑ i : Fin 704, χ (704 * b.toNat + i) * (shards h e).rel.high s () l (.base (.inr (.inl (b, i)))) x =
        ∑ i ∈ range 704, χ (i + 704 * b.toNat) * f (i + 704 * b.toNat) := by
      rw [sum_range]; refine sum_congr rfl fun i _ => ?_
      rw [← hf _ (show 704 * b.toNat + i.val < _ by cases b <;> simp <;> omega), Nat.add_comm i.val]; rfl
    have base : ∑ b, χ ((shard (cap := cap) h e).con (.base b)) * (shards h e).rel.high s () l (.base b) x =
        ∑ k, χ (1433 + (shard (cap := cap) h e).at' k) * (x (.inl (.inr k)) * x (.inl (.inr k)) + x (.inl (.inr k))) +
        ∑ hi ∈ range 2, ∑ lo ∈ range 704, χ (lo + 704 * hi) * f (lo + 704 * hi) := by
      refine (Fintype.sum_sum_type _).trans (congrArg₂ _ rfl ((Fintype.sum_sum_type _).trans ?_))
      refine (congrArg₂ _ rfl (sum_eq_zero fun a _ => a.1.elim)).trans ?_
      rw [add_zero, sum_range_succ, sum_range_one]
      exact (Fintype.sum_prod_type _).trans ((Fintype.sum_bool _).trans ((add_comm _ _).trans (congrArg₂ _ (this false) (this true))))
    have prod : ∑ d, χ ((shard (cap := cap) h e).con (.product d)) * (shards h e).rel.high s () l (.product d) x =
        ∑ i : Fin 24, χ (704 * 2 + (24 - 1 - i)) * f (704 * 2 + (24 - 1 - i)) :=
      sum_congr rfl fun d _ => congrArg _ (hf (.product d) (by show 1408 + _ < _; omega)).symm
    rw [base, prod]
    show _ + χ (704 * 2 + 24) * f (704 * 2 + 24) = _
    ring
/-- The names of the bits of a row and of the two keys. -/
def rowName (i : ℕ) : Fin 640 := .ofNat _ i
def keyName (long : Bool) (i : ℕ) : Bool × Nets.KeyBit long := (keyBit long i).getD (false, ⟨0, by omega⟩)
theorem good {c p} (hc : Holds c 640 (2 * keyBits long) 24 (rotation long p)) :
    Good rowBit (keyBit long) rowName (keyName long) 640 (2 * keyBits long) 24 (rotation long p) where
  formed := hc.formed
  depth := hc.depth
  outs := hc.outs
  rowName i hi := by rw [rowBit, dif_pos hi]; exact congrArg some (Fin.ext (Nat.mod_eq_of_lt hi).symm)
  keyName i hi := by
    unfold keyName keyBit; split_ifs
    exacts [rfl, rfl, by omega]
  one := by have := keyBits_le long; rw [keyBit, dif_neg (by omega), dif_neg (by omega)]
theorem keyName_val {i : ℕ} (hi : i < 2 * keyBits long) :
    (keyName long i).1 = decide (keyBits long ≤ i) ∧ (keyName long i).2.val = i % keyBits long := by
  unfold keyName keyBit; split_ifs with a b
  · exact ⟨by simpa using a, (Nat.mod_eq_of_lt a).symm⟩
  · exact ⟨by simpa using a, by rw [Nat.mod_eq_sub_mod (not_lt.1 a), Nat.mod_eq_of_lt b]; rfl⟩
  · omega
end VrfRefine.Rotatable
