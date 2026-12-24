import Validator.Statement
import Validator.ValidatorParts.Main
import Validator.ValidatorProofs.Dual
import Validator.ValidatorProofs.Sponge
import LayoutProtocol.ClaimLayerKnowledge
import LayoutProtocol.Decoder
/-! The statement's polynomials in the terms of the base definitions; fractions are unique; Johnson's count; Few. -/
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
/-- Tables of degree below k that fit many columns. -/
theorem lists {n k w : ℕ} (hn : n ≤ 2 ^ 26) (k0 : 0 < k) {x : ℕ → F} (i : Set.InjOn x (range n)) (u : ℕ → Fin w → F) :
    {Φ : Fin w → F[X] | (∀ r, (Φ r).degree < k) ∧ 257 * n * k < 256 * #{q ∈ range n | ∀ r, (Φ r).eval (x q) = u q r} ^ 2}.encard ≤ 2 ^ 22 := by
  refine not_lt.1 fun l => ?_
  obtain ⟨t, sub, ct⟩ := Set.exists_subset_encard_eq (k := (2 ^ 22 + 1 : ℕ)) (Order.add_one_le_of_lt l)
  lift t to Finset (Fin w → F[X]) using Set.finite_of_encard_eq_coe ct
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at ct
  have ne : t.Nonempty := card_pos.1 (by omega)
  obtain ⟨Φ0, m0, lo⟩ := t.exists_min_image (fun Φ => #{q ∈ range n | ∀ r, (Φ r).eval (x q) = u q r}) ne
  have big := (sub m0).2
  generalize #{q ∈ range n | ∀ r, (Φ0 r).eval (x q) = u q r} = a at lo big
  choose! S s c using fun Φ m => exists_subset_card_eq (lo Φ m)
  have j := ClaimLayer.LayerProofs.johnson (range n) t (fun Φ => S Φ ∩ range n) (a := a) (j := k - 1) ne (fun _ => inter_subset_right)
    (fun Φ m => by rw [inter_eq_left.2 ((s Φ m).trans (filter_subset _ _)), c Φ m]) fun Φ m Ψ m' e => not_lt.1 fun y => e (funext fun r =>
      vanish (S := S Φ ∩ range n ∩ (S Ψ ∩ range n)) (i.mono (coe_subset.2 (inter_subset_left.trans inter_subset_right)))
        (((degree_sub_le _ _).trans_lt (max_lt ((sub m).1 r) ((sub m').1 r))).trans_le (Nat.cast_le.2 (by omega))) fun q z =>
        ((mem_filter.1 (s Φ m (mem_inter.1 (mem_inter.1 z).1).1)).2 r).trans ((mem_filter.1 (s Ψ m' (mem_inter.1 (mem_inter.1 z).2).1)).2 r).symm)
  rw [ct, card_range] at j
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0.ne'
  have h1 : n ≤ 2 ^ 13 * a := Nat.le_of_not_lt fun y => by nlinarith
  zify at big h1
  simp only [Nat.succ_sub_one] at j
  push_cast at j
  have := mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg a)
  have := mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg k)
  have := Int.natCast_nonneg n
  nlinarith
theorem few {X : Type} (M : Mods X) : Few (mkV M) := by
  refine ⟨fun z U => ?_, fun S U => ?_⟩
  · generalize hk : 2 ^ z.lm * z.H = k
    by_cases h : z.n ≤ 2 ^ 26 ∧ 0 < k
    swap
    · refine (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_)).trans_le zero_le
      exact fun a ⟨x, _, _, _, _, _, _, _, y⟩ => h ⟨x, hk ▸ Nat.zero_lt_of_lt (y 0 (by decide)).2.1⟩
    have i : Set.InjOn (sp (mkV M).om) (range z.n) := fun p a q b e => by
      have a := (mem_range.1 a).trans_le h.1
      have b := (mem_range.1 b).trans_le h.1
      exact om_inj (by omega) (by omega) ((sp_om a).symm.trans (e.trans (sp_om b)))
    have l := lists h.1 h.2 i fun q (r : Fin z.w) => z.word (mkV M) (U q) r
    have o : {Φ : Fin z.w → F[X] | ∀ r : Fin z.w, Frac (k - 1) {q ∈ range z.n | (mkV M).pass z q (U q)} (sp (mkV M).om) (fun q => z.word (mkV M) (U q) r)
        (nov (2 ^ z.lm) ^ z.H) (Φ r)}.encard ≤ 1 := Set.encard_le_one_iff.2 fun _ _ a b => funext fun r => (a r).uniq (i.mono (coe_subset.2 (filter_subset _ _))) (b r)
    refine (encard_le (fun a (y : (Fin z.w → F[X]) × ℕ × ℕ) => k ≤ 2 ^ 32 ∧ y.2.2 < 16 ∧ ∃ φ : ℕ → ℕ → ℕ, (∀ r, y.1 r = poly TF.toList k (φ r)) ∧ ∀ n < 1600,
      let m := 200 * (y.2.1 / (k / 2 ^ z.g)) + n / 8; let I := 2 ^ z.g * (y.2.1 % (k / 2 ^ z.g)) + m % 2 ^ z.g
      m / 2 ^ z.g < z.w ∧ I < k ∧ a.bit n = (φ (m / 2 ^ z.g) I).testBit (8 * y.2.2 + n % 8)) ?_ ?_).trans ((Set.encard_prod.trans_le
        (mul_le_mul' ((Set.encard_union_le _ _).trans (add_le_add l o)) (Set.encard_prod.trans (congrArg₂ _ (iio (2 ^ 17)) (iio 16))).le)).trans (by norm_num))
    · rintro a ⟨-, -, φ, c, x, hx, u, hu, e⟩
      rw [hk] at c e
      have f := fun (p : ℕ → Prop) [DecidablePred p] => (card_filter_le (range z.n) p).trans_eq (card_range _)
      have kn : k ≤ 2 ^ 32 := c.elim (fun c => by have := c.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (f _) 2)); nlinarith [h.1])
        fun c => by obtain ⟨_, _, _, -, -, -, y, -⟩ := c _ (e 0 (by decide)).1; have := y.trans_le (f _); omega
      refine ⟨(fun r => poly TF.toList k (φ r), x, u), ⟨c.imp (fun c => ⟨fun r => poly_deg _ kn _, ?_⟩) fun c r => c r r.2, hx, hu⟩, kn, hu, φ, fun _ => rfl, e⟩
      convert c using 5
      exact Fin.forall_iff
    · rintro a a' y ⟨kn, hu, φ, c, e⟩ ⟨-, -, φ', c', e'⟩
      refine St.bit_ext fun n l => ?_
      obtain ⟨x, v, t⟩ := e n l
      rw [t, (e' n l).2.2]
      exact span_bit tf_li ((sp_tf _).symm.trans ((poly_cf _ kn _ v).symm.trans ((congrArg _ ((c ⟨_, x⟩).symm.trans (c' ⟨_, x⟩))).trans
        ((poly_cf _ kn _ v).trans (sp_tf _))))) (by omega)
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
