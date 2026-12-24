import Validator.Statement
import Validator.ValidatorParts.Main
import Validator.ValidatorProofs.Dual
import Validator.ValidatorProofs.Sponge
import LayoutProtocol.ClaimLayerKnowledge
import LayoutProtocol.Decoder
/-! The statement's polynomials; fractions are unique; Few. -/
open Finset Polynomial Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
theorem nov_eq {I} (h : I < 2 ^ 32) : nov I = (Xp I).map (algebraMap F2 F) := by
  have : ∀ i, (fun p : F[X] => p ^ 2 + p)^[i] X = (sP i).map (algebraMap F2 F) := fun i => by
    induction i with
    | zero => exact (map_X _).symm
    | succ i ih => rw [Function.iterate_succ_apply', ih, sP, Polynomial.map_add, Polynomial.map_pow]
  rw [nov, Xp_eq h, Polynomial.map_prod]
  exact prod_congr rfl fun i _ => by rw [this]; split <;> simp
theorem sp_eq (a : V) {m} (h : m ≤ a.size) (n) : sp (a.toList.take m) n = span a m n := by
  rw [sp, span, sum_eq, List.length_take, Array.length_toList, min_eq_left h]
  exact sum_congr rfl fun i l => by have := mem_range.1 l; simp [List.getD_eq_getElem?_getD, this, this.trans_le h]
theorem sp_ze (n) : sp (ZE.toList.take 16) n = sy n := sp_eq _ (by decide +kernel) n
theorem sp_wt (n) : sp WC.toList n = wt n := List.take_of_length_le (l := WC.toList) (i := 16) (by decide +kernel) ▸ sp_eq _ (by decide +kernel) n
theorem sp_tf (n) : sp TF.toList n = span TF 128 n := List.take_of_length_le (l := TF.toList) (i := 128) (by decide +kernel) ▸ sp_eq _ (by decide +kernel) n
theorem sp_om {n} (h : n < 2 ^ 26) : sp (CB.toList.take 26) n = om n := by
  rw [sp_eq _ (by decide +kernel), om, span, span, sum_eq, sum_eq]
  exact sum_subset (range_mono (by decide)) fun i _ m => if_neg (by
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by simpa using m)))]; simp)
theorem span_bit {a : V} {n} (li : LinearIndependent F2 fun i : Fin n => a[i.1]!) {p q} (e : span a n p = span a n q) {i} (l : i < n) :
    p.testBit i = q.testBit i := by
  have k : ∀ p, span a n (p % 2 ^ n) = span a n p := fun p => by
    rw [span_eq, span_eq]; exact sum_congr rfl fun i m => by simp [Nat.testBit_mod_two_pow, mem_range.1 m]
  have := congrArg (·.testBit i) (span_inj li (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) ((k p).trans (e.trans (k q).symm)))
  simpa [Nat.testBit_mod_two_pow, l] using this
theorem poly_eq (β) {k} (h : k ≤ 2 ^ 32) (φ) : poly β k φ = ∑ i ∈ range k, C (sp β (φ i)) * (Xp i).map (algebraMap F2 F) :=
  sum_congr rfl fun i m => by rw [nov_eq ((mem_range.1 m).trans_le h)]
theorem poly_cf (β) {k} (h : k ≤ 2 ^ 32) (φ) {i} (l : i < k) : cf F i (poly β k φ) = sp β (φ i) := by rw [poly_eq β h, cf_sum, if_pos l]
theorem poly_deg (β) {k} (h : k ≤ 2 ^ 32) (φ) : (poly β k φ).degree < k := poly_eq β h φ ▸ nov_deg _ _
theorem vanish {S : Finset ℕ} {x : ℕ → F} (i : Set.InjOn x S) {p q : F[X]} (d : (p - q).degree < #S) (e : ∀ s ∈ S, p.eval (x s) = q.eval (x s)) : p = q :=
  eq_of_degree_sub_lt_of_eval_index_eq S i d e
theorem Frac.uniq {d} {S : Finset ℕ} {x u M w w'} (i : Set.InjOn x S) : Frac d S x u M w → Frac d S x u M w' → w = w' := by
  rintro ⟨b, D, P, a1, a2, a3, a4, a5, rfl⟩ ⟨b', D', P', b1, b2, b3, b4, b5, rfl⟩
  rw [ClaimLayer.LayerProofs.div_of_cross (P := P) (P' := P') a1 b1 (vanish i (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_sub_le _ _).trans_lt (max_lt
    (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega)))))) fun s m => by rw [eval_mul, eval_mul, ← a5 s m, ← b5 s m]; ring)]
theorem St.bit_ext {a b : St} (h : ∀ n < 1600, a.bit n = b.bit n) : a = b := St_ext fun i l => ubit_ext fun z k => by
  have := h (64 * i + z) (by omega)
  rwa [St.bit, St.bit, show (64 * i + z) / 64 = i by omega, show (64 * i + z) % 64 = z by omega] at this
theorem encard_le {α β : Type} [Nonempty β] {A : Set α} {B : Set β} (R : α → β → Prop) (h : ∀ a ∈ A, ∃ b ∈ B, R a b) (u : ∀ a a' b, R a b → R a' b → a = a') :
    A.encard ≤ B.encard := by
  choose! f m r using h
  exact Set.encard_le_encard_of_injOn m fun a x a' y e => u _ _ _ (r a x) (e ▸ r a' y)
theorem iio (n : ℕ) : (Set.Iio n).encard = n := by rw [← coe_range, Set.encard_coe_eq_coe_finsetCard, card_range]
theorem Table.uniq {X : Type} (M : Mods X) : ∀ {l U φ φ'}, Table (mkV M) l U φ → Table (mkV M) l U φ' → φ = φ'
  | [], _, _, _, a, b => a.trans b.symm
  | z :: _, U, φ, φ', ⟨n, _, a, ψ, c, d⟩, ⟨_, _, a', ψ', c', d'⟩ => funext fun J => by
    obtain rfl := c.uniq M c'
    have a := a J
    have a' := a' J
    generalize 2 ^ z.lm * z.H = k at *
    split_ifs at a a' with l
    swap
    · omega
    have r := Nat.div_lt_of_lt_mul l
    have v := Nat.mod_lt J (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt l))
    have kn : k ≤ 2 ^ 32 := by
      obtain ⟨_, _, _, -, -, -, y, -⟩ := d _ r
      have := y.trans_le ((card_filter_le _ _).trans_eq (card_range _)); omega
    have e := congrArg (cf F (J % k)) ((d _ r).uniq (fun p x q y e => by
      have x := (mem_range.1 (mem_filter.1 x).1).trans_le n
      have y := (mem_range.1 (mem_filter.1 y).1).trans_le n
      exact om_inj (by omega) (by omega) ((sp_om x).symm.trans (e.trans (sp_om y)))) (d' _ r))
    rw [poly_cf _ kn _ v, poly_cf _ kn _ v, Nat.div_add_mod] at e
    refine Nat.eq_of_testBit_eq fun i => (lt_or_ge i 128).elim (span_bit tf_li ((sp_tf _).symm.trans (e.trans (sp_tf _)))) fun g => ?_
    rw [Nat.testBit_lt_two_pow (a.trans_le (Nat.pow_le_pow_right two_pos g)), Nat.testBit_lt_two_pow (a'.trans_le (Nat.pow_le_pow_right two_pos g))]
theorem few {X : Type} (M : Mods X) : Few (mkV M) := by
  refine ⟨fun _ _ _ a _ b => a.uniq M b, fun S U => ?_⟩
  · refine (encard_le (fun a (y : ℕ × ℕ × ℕ) => y.2.1 < 4 ∧ y.2.2 < 16 ∧ ∃ φ : ℕ → ℕ, Frac 6496 {p ∈ range (2 ^ 16) | p ∈ S} (sp WC.toList)
      (fun p => sp (mkV M).ze (val (((U p).drop (16 + 2 * y.1)).take 2))) (nov 4 ^ 1624) (poly (mkV M).ze 6496 φ) ∧
      ∀ n < 1600, a.bit n = (φ (4 * (if n < 1560 then n + 64 else n - 1539) + y.2.1)).testBit y.2.2) ?_ ?_).trans ((Set.encard_prod.trans
        (congrArg₂ _ (iio 2048) (Set.encard_prod.trans (congrArg₂ _ (iio 4) (iio 16))))).trans_le (by norm_num))
    · exact fun a ⟨j, hj, φ, c, p, hp, b, hb, e⟩ => ⟨(j, p, b), ⟨hj, hp, hb⟩, hp, hb, φ, c, e⟩
    · rintro a a' y ⟨hp, hb, φ, c, e⟩ ⟨-, -, φ', c', e'⟩
      have q := c.uniq (fun p a q b e => wt_inj (mem_range.1 (mem_filter.1 a).1) (mem_range.1 (mem_filter.1 b).1) ((sp_wt p).symm.trans (e.trans (sp_wt q)))) c'
      refine St.bit_ext fun n l => ?_
      have v : 4 * (if n < 1560 then n + 64 else n - 1539) + y.2.1 < 6496 := by split <;> omega
      rw [e n l, e' n l]
      exact span_bit (li_le (by decide) ze_li) ((sp_ze _).symm.trans ((poly_cf _ (by norm_num) _ v).symm.trans ((congrArg _ q).trans
        ((poly_cf _ (by norm_num) _ v).trans (sp_ze _))))) hb
end ByteValidator
#print axioms ByteValidator.few
