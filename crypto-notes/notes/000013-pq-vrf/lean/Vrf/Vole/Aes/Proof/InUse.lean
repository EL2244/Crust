import Vrf.Vole.Aes.Proof.Assemble
/-! # The count for the proof of lean.c and the crate -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Common Finset Function Equiv Cipher

/-- The first c bits of two blocks. -/
def cutAt (c : ℕ) : Blk × Blk →+ Bits (Fin c) where
  toFun z k := (if k.val < 128 then z.1 else z.2) ⟨k % 128, Nat.mod_lt _ (by omega)⟩
  map_zero' := by funext k; simp
  map_add' a b := by funext k; simp only [Pi.add_apply]; split <;> rfl
theorem level_cutAt {c : ℕ} (hc : c ≤ 256) : Level (cutAt c) := by
  have sj : Surjective (cutAt c) := fun y => ⟨(idx y, fun k => if h : k.val + 128 < c then y ⟨_, h⟩ else 0), funext fun k => by
    have := k.2
    by_cases h : k.val < 128
    · simp [cutAt, idx, h, Nat.mod_eq_of_lt h]
    · simp [cutAt, h, show k.val % 128 + 128 = k by omega]⟩
  intro y
  have e := card_eq_sum_card_fiberwise (f := cutAt c) (s := univ) (t := univ) (by simp)
  rw [sum_congr rfl fun y' _ => AddMonoidHom.card_fiber_eq_of_mem_range (cutAt c) (sj y') (sj y), sum_const, card_univ,
    Fintype.card_prod, card_blk, card_univ, smul_eq_mul, mul_comm (Fintype.card _)] at e
  rw [show (2 : ℕ) ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num, e]
  congr!
theorem num_inj {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) (h : num a = num b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 128
  · have := congrFun h ⟨i, hi⟩
    simp only [num] at this
    cases ea : a.testBit i <;> cases eb : b.testBit i <;> simp_all
  · have p := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le p), Nat.testBit_lt_two_pow (hb.trans_le p)]
variable {P : Params}
/-- The addresses of the keys are distinct. -/
def address (ok : P.Ok) : Slot P.G ↪ Blk where
  toFun k := num (k.2.elim (fun t => nodeAt k.1 (t.val + 1)) fun n => leafAt k.1 n.val)
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have := ok.trees; have := ok.depth i; have := ok.depth j; have := i.2; have := j.2
    rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
      have e := num_inj (by simp only [Sum.elim_inl, Sum.elim_inr, nodeAt, leafAt]; omega)
        (by simp only [Sum.elim_inl, Sum.elim_inr, nodeAt, leafAt]; omega) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, nodeAt, leafAt] at e
    · obtain rfl : i = j := Fin.ext (by omega)
      rw [show a = b from Fin.ext (by omega)]
    · omega
    · omega
    · obtain rfl : i = j := Fin.ext (by omega)
      rw [show a = b from Fin.ext (by omega)]
theorem val_under (h ω σ a x) : val (tables P h ω) (under σ a x) = ω.1 (ω.2 σ (num a)) x := (rfl)
theorem address_node (ok : P.Ok) (i t) : address ok ⟨i, .inl t⟩ = num (nodeAt i (t + 1)) := (rfl)
theorem address_leaf (ok : P.Ok) (i n) : address ok ⟨i, .inr n⟩ = num (leafAt i n) := (rfl)
theorem val_com (h ω) (σ : Dg) (i j s) (k : Fin P.c) : (val (tables P h ω) (leaf P σ i j s)).1 k =
    (ω.1 (ω.2 σ (num (leafAt i 0))) (s + idx j) + ω.1 (ω.2 σ (num (leafAt i (k.val / 128 + 1)))) (s + idx j))
      ⟨k % 128, Nat.mod_lt _ (by omega)⟩ := by
  have := k.2
  have b : k.val / 128 < blocks P i := by unfold blocks; omega
  rw [add_comm]
  simp only [leaf, val_bind, val_all, val_pure, val_under, b, dif_pos]
theorem cutAt_apply {c} (f : ℕ → Blk) (hc : c ≤ 256) (k : Fin c) :
    cutAt c (f 1, f 2) k = f (k.val / 128 + 1) ⟨k % 128, Nat.mod_lt _ (by omega)⟩ := by
  have := k.2
  by_cases c : k.val < 128
  · rw [Nat.div_eq_of_lt c]; exact congrFun (if_pos c) _
  · rw [show k.val / 128 = 1 by omega]; exact congrFun (if_neg c) _
theorem ciphers_ops (ok : P.Ok) (h ω) (σ : Dg) :
    Ciphers (cutAt P.c) (ops P) (tables P h ω) σ fun k => ω.1 (ω.2 σ (address ok k)) := by
  refine ⟨⟨node P, rfl, fun i t j s => by beta_reduce; rw [address_node, node, val_map, val_under]⟩, fun i j s => funext fun k => ?_⟩
  beta_reduce
  rw [address_leaf, address_leaf, address_leaf, Fin.val_zero, Fin.val_one, Fin.val_two]
  exact (val_com h ω σ i j s k).trans (cutAt_apply (fun n => ω.1 (ω.2 σ (num (leafAt i 0))) (s + idx j) +
    ω.1 (ω.2 σ (num (leafAt i n))) (s + idx j)) ok.short k).symm
theorem pr_mono' {Ω : Type} {i i' : Fintype Ω} {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : @pr Ω i E ≤ @pr Ω i' E' := by
  rw [Subsingleton.elim i i']; exact pr_mono h
theorem inUse : InUse := by
  intro P W ε ok H σ
  refine le_trans ?_ ((H (Fin P.tl) Empty _ P.dm 4 P.R _ (level_cutAt ok.short) (by simp)).2 Dg (address ok) σ)
  rw [riskDerived, @mass_unif _ (_) (_) _, @mass_unif _ (_) (_) _]
  refine pr_mono' fun ω e few => ?_
  obtain ⟨h, F, lt⟩ := e
  exact lt.not_ge (few _ _ (ops P) _ σ (ciphers_ops ok h ω σ) F)
end Vrf.Vole.Aes
