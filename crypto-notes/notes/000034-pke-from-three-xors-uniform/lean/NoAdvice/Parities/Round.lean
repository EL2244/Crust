import NoAdvice.Parities.Delegation
import ThreeXors.AnyPredicate.NoisyParities.SecurityOfOneRound

/-! # Rounds that halve the address

A table with short addresses has low rank, so it is in two parts for free. Given such a generator, a round doubles the
length of the address. It takes a table of lookups and replaces the short table to which it delegates by the old
generator. This only adds something that looks independent, so the result is pseudorandom. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Finset

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {L Pl : Type} [Coded L] [Fintype L] [Nonempty L] [Coded Pl]
  [Fintype Pl] [Nonempty Pl] {N N' f A A₁ A₂ B z : α → ℕ}

/-- A uniform table with addresses of N bits has rank at most 2^N. -/
theorem TwoParts.random (hN : LogSize e N) (hf : LogSize e f) : TwoParts e Unit N f A₁ N z := by
  have := hN.cube
  have := hf.cube.piConst Unit
  refine ⟨⟨fun _ => F2⟩, ⟨fun a => V (N a) × (Unit → V (f a)) → F2⟩, ⟨fun a => V (N a)⟩, fun _ k => k.2, fun _ _ _ => 0,
    fun _ _ j x => if x.1 = j then 1 else 0, fun _ k j y => k.2 (j, y), .const, by dsimp only; ptime, hN.cube, by simp,
    PTime.var.snd, by dsimp only; ptime, by dsimp only; ptime, .zero (by ptime), fun O _ => .of_eq fun a => ?_,
    fun a w x => (pr_eq_zero _ (by simp)).trans_le (by positivity)⟩
  exact (law_snd _).trans (law_bijective (Equiv.curry (O.T a) _ F2).symm.bijective)

/-- **One round.** The new generator has the long addresses, and its part of low rank has the old rank. -/
theorem Delegates.twoParts (h : Delegates e L N N' f A B fun a => z a + 1)
    (old : TwoParts e Pl N' f A₁ A₂ fun a => z a + (A a + 1)) (hN : LogSize e N) (hN' : LogSize e N') (hf : LogSize e f)
    (hA : LogSize e A₁) (hB : LogSize e B) (le : ∀ a, B a ≤ A₁ a + A a) :
    TwoParts e (L ⊕ Pl) N f (fun a => A₁ a + (A a + 1)) A₂ z := by
  obtain ⟨W, Y, I, T, weight, address, R, P, hW, hY, hI, count, hT, hweight, haddress, hR, hP, secure, rare⟩ := h
  obtain ⟨W', S, J, F, P', E, C, hW', hS, hJ, few, hF, hE, hC, hP', secure', rare'⟩ := old
  have := hN.cube
  have := hN'.cube
  have hL := hf.cube.piConst L
  have := hf.cube.piConst Pl
  have blocks := hf.cube.piConst (L ⊕ Pl)
  have hX := hN.cube.prod blocks
  refine ⟨⟨fun a => W.T a × W'.T a⟩, ⟨fun a => ((L ⊕ Pl → V (f a)) → Y.T a) × ((L → V (f a)) → S.T a)⟩, J,
    fun a k x => T a k.1.1 (k.2.1 x.2) x.1 + ∑ i, weight a k.1.1 i (x.1, fun l => x.2 (.inl l)) *
      (R a (fun y => k.2.1 (Sum.elim y fun l => x.2 (.inr l)))
          (address a k.1.1 i (x.1, fun l => x.2 (.inl l)), fun l => x.2 (.inl l)) +
        F a (k.1.2, k.2.2 fun l => x.2 (.inl l))
          (address a k.1.1 i (x.1, fun l => x.2 (.inl l)), fun l => x.2 (.inr l))),
    fun a k x => P a (k.1.1, fun y => k.2.1 (Sum.elim y fun l => x.2 (.inr l))) (x.1, fun l => x.2 (.inl l)) +
      ∑ i, weight a k.1.1 i (x.1, fun l => x.2 (.inl l)) * P' a (k.1.2, k.2.2 fun l => x.2 (.inl l))
        (address a k.1.1 i (x.1, fun l => x.2 (.inl l)), fun l => x.2 (.inr l)),
    fun a w j x => ∑ i, weight a w.1 i (x.1, fun l => x.2 (.inl l)) *
      E a w.2 j (address a w.1 i (x.1, fun l => x.2 (.inl l)), fun l => x.2 (.inr l)),
    fun a k j y => C a (k.1.2, k.2.2 fun l => y (.inl l)) j fun l => y (.inr l), hW.prod hW',
    (Fair.arrow blocks hY).prod (.arrow hL hS), hJ, few, ?_, ?_, ?_, ?_, fun O hO => ?_, fun a w x => ?_⟩ <;> dsimp only
  · ptime
  · ptime
  · ptime
  · -- The new products are blind to the new blocks, and the old products to the old ones.
    let Key (a) := (W.T a × W'.T a) × ((L ⊕ Pl → V (f a)) → Y.T a) × ((L → V (f a)) → S.T a)
    have new :=
      BlindSum.subst (e := ext e Key) (R := fun _ _ => OffBlock) (T := fun p => P p.1) (R' := fun _ => OffBlock)
        (hP.pull _ (ptree_ext.ext_map fun a => W.T a × ((L → V (f a)) → Y.T a))) hB.two_pow.weaken
        (Sum.inl : L → L ⊕ Pl)
        (fun p (x : V (N p.1) × _) => (p.2.1.1, fun y => p.2.2.1 (Sum.elim y fun l => x.2 (.inr l))))
        (fun _ x => (x.1, fun l => x.2 (.inl l))) (by unfold Key; ptime) (by ptime) fun p j x x' same =>
          ⟨by simp only [fun l => same.2 (.inr l) nofun], same.1, fun l ne => same.2 _ (Sum.inl_injective.ne ne)⟩
    have fixed {n m : ℕ} {j : Pl} {x x' : V n × (L ⊕ Pl → V m)} (same : OffBlock (.inr j) x x') (l) :
      x.2 (.inl l) = x'.2 (.inl l) := same.2 _ nofun
    have old := BlindSum.subst (e := ext (ext e Key) fun p => I.T p.1) (R := fun _ _ => OffBlock)
      (T := fun q => P' q.1.1) (R' := fun _ => OffBlock)
      (hP'.pull _ ((ptree_ext.pull _ ptree_ext).ext_map fun a => W'.T a × S.T a)) hA.two_pow.weaken.weaken
      (Sum.inr : Pl → L ⊕ Pl) (fun q (x : V (N q.1.1) × _) => (q.1.2.1.2, q.1.2.2.2 fun l => x.2 (.inl l)))
      (fun q x => (address q.1.1 q.1.2.1.1 q.2 (x.1, fun l => x.2 (.inl l)), fun l => x.2 (.inr l)))
      (by unfold Key; ptime) (by unfold Key; ptime) fun q j x x' same =>
        ⟨by simp only [fixed same], by simp only [fixed same, same.1], fun l ne => same.2 _ (Sum.inr_injective.ne ne)⟩
    refine (BlindSum.add (n := fun p => 2 ^ B p.1) new (.sum (n := fun p => 1 * 2 ^ A₁ p.1)
      (.mul (.of_blind (.inr (Classical.arbitrary Pl)) (by unfold Key; ptime) fun _ _ _ same => ?_) old) hI.weaken
      hX.weaken)).mono fun p => ?_
    · simp only [fixed same, same.1]
    · refine (Nat.add_le_add (Nat.pow_le_pow_right two_pos (le p.1)) (Nat.mul_le_mul_right _ (count p.1))).trans_eq ?_
      ring
  · let Rows (a) := O.T a × (L ⊕ Pl → V (f a))
    let Old (a) := (O.T a × (L → V (f a))) × V (N' a) × (Pl → V (f a)) → F2
    let added (a) (w : W.T a) (u : Old a) (p : O.T a × V (N a) × (L ⊕ Pl → V (f a))) : F2 :=
      ∑ i, weight a w i (p.2.1, fun l => p.2.2 (.inl l)) *
        u ((p.1, fun l => p.2.2 (.inl l)), address a w i (p.2.1, fun l => p.2.2 (.inl l)), fun l => p.2.2 (.inr l))
    let short (a) (y : Rows a → Y.T a) : Old a := fun p => R a (fun b => y (p.1.1, Sum.elim b p.2.2)) (p.2.1, p.1.2)
    -- First the old generator becomes uniform and hides the short table. Then the table of lookups becomes uniform.
    have first := Secure.step (Y := fun a (u : Old a) => u) (secure' ⟨fun a => O.T a × (L → V (f a))⟩ (hO.prod hL))
      (fun a (ξ : W.T a × (Rows a → Y.T a)) u p =>
        T a ξ.1 (ξ.2 (p.1, p.2.2)) p.2.1 + added a ξ.1 (fun s => short a ξ.2 s + u s) p)
      (hW.prod (.arrow (hO.prod blocks) hY)).coins (by dsimp only [added, short, Rows, Old]; ptime)
    have second := Secure.step (Y := fun a (t : W.T a × (Rows a → V (N a) → F2)) => t)
      (LooksUniform.shared_index T secure (hO.prod blocks) hY.coins (by ptime) hT)
      (fun a (u : Old a) t p => t.2 (p.1, p.2.2) p.2.1 + added a t.1 u p) (by unfold Old; ptime)
      (by dsimp only [added, Rows, Old]; ptime)
    refine (first.congr (fun a => ?_) fun a => ?_).trans (second.congr (fun _ => rfl) fun a => Eq.symm ?_)
    · exact Eq.trans rfl (law_equiv (⟨fun ω => ((ω.1.1, fun r => (ω.2 r.1).1 r.2), ω.1.2, fun r => (ω.2 r.1).2 r.2),
        fun ξ => ((ξ.1.1, ξ.2.1), fun o => (fun y => ξ.1.2 (o, y), fun y => ξ.2.2 (o, y))),
        fun _ => rfl, fun _ => rfl⟩ :
          (W.T a × W'.T a) × (O.T a → ((L ⊕ Pl → V (f a)) → Y.T a) × ((L → V (f a)) → S.T a)) ≃
            (W.T a × (Rows a → Y.T a)) × W'.T a × (O.T a × (L → V (f a)) → S.T a))
        fun ξ p => T a ξ.1.1 (ξ.1.2 (p.1, p.2.2)) p.2.1 +
          added a ξ.1.1 (fun s => short a ξ.1.2 s + F a (ξ.2.1, ξ.2.2 s.1) s.2) p)
    · refine (law_prod' _).trans (Eq.trans (Law.bind_congr _ fun ξ => ?_) (law_prod _).symm)
      exact (law_comp (law_add_left (short a ξ.2)) fun u p => T a ξ.1 (ξ.2 (p.1, p.2.2)) p.2.1 + added a ξ.1 u p).symm
    · refine law_prod_const fun u => law_prod_const fun w => ?_
      exact (law_equiv (⟨fun t p => t (p.1, p.2.2) p.2.1, fun t r x => t (r.1, x, r.2), fun _ => rfl, fun _ => rfl⟩ :
        (Rows a → V (N a) → F2) ≃ (O.T a × V (N a) × (L ⊕ Pl → V (f a)) → F2)) (· + added a w u)).trans
          (law_add_right _)
  · -- An entry is wrong only if the table of lookups is wrong there, or one of the 2^A old entries that it reads.
    let x₁ := (x.1, fun l => x.2 (.inl l))
    let x₂ (i) := (address a w.1 i x₁, fun l => x.2 (.inr l))
    have errors := NoisyParity.ra_err () x₁.2 (rare a w.1 x₁) fun i => rare' a w.2 (x₂ i)
    have secrets : (law fun σ : ((L ⊕ Pl → V (f a)) → Y.T a) × ((L → V (f a)) → S.T a) =>
        (fun (_ : Unit) y => σ.1 (Sum.elim y fun l => x.2 (.inr l)), σ.2)) = unif _ :=
      law_pair_unif ((law_comp (law_restrict (e := fun y : L → V (f a) => Sum.elim y fun l => x.2 (.inr l))
        fun _ _ eq => funext fun l => congrFun eq (.inl l)) fun y (_ : Unit) => y).trans
          (law_bijective ⟨fun _ _ eq => congrFun eq (), fun y => ⟨y (), rfl⟩⟩)) fun _ => law_id
    rw [← secrets, pr_law] at errors
    refine le_trans (Law.pr_mono _ fun σ ne => ?_) (errors.trans ?_)
    · refine Classical.byContradiction fun none => ne ?_
      simp only [not_or, not_exists, ne_eq, not_not, x₁, x₂] at none
      simp only [← none.1, none.2, mul_add, sum_add_distrib, add_assoc, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm, show Sum.elim (fun l => x.2 (.inl l)) (fun l => x.2 (.inr l)) = x.2 from Sum.elim_comp_inl_inr _]
    · refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (count a)) (by positivity))).trans_eq ?_
      push_cast
      rw [pow_add, pow_add, pow_add]
      field_simp
      ring

/-- A constant number of rounds. -/
theorem exists_rounds (L : Type) [Coded L] [Fintype L] [Nonempty L] (i : ℕ) :
    ∃ (Pl : Type) (_ : Coded Pl) (_ : Fintype Pl) (_ : Nonempty Pl), Fintype.card Pl = 1 + i * Fintype.card L ∧
      ∀ {α : Type} [HasInput α] {e : α → Unif.Tree} {N f A ρ z top : α → ℕ}, LogSize e N → LogSize e f → LogSize e A →
        LogSize e ρ → LogSize e z → (∀ a, z a + i * (A a + 1) ≤ top a) →
        (∀ t < i, ∀ z : α → ℕ, LogSize e z → (∀ a, z a ≤ top a) →
          Delegates e L (fun a => 2 ^ (t + 1) * N a) (fun a => 2 ^ t * N a) f A (fun a => ρ a + A a) fun a => z a + 1) →
        TwoParts e Pl (fun a => 2 ^ i * N a) f (fun a => ρ a + i * (A a + 1)) N z := by
  induction i with
  | zero =>
    exact ⟨Unit, inferInstance, inferInstance, inferInstance, by simp,
      fun hN hf _ _ _ _ _ => by simpa only [pow_zero, one_mul] using TwoParts.random hN hf⟩
  | succ i ih =>
    obtain ⟨Pl, _, _, _, card, ih⟩ := ih
    refine ⟨L ⊕ Pl, inferInstance, inferInstance, inferInstance, by rw [Fintype.card_sum, card]; ring,
      fun hN hf hA hρ hz le delegates => ?_⟩
    simp only [add_mul i, one_mul] at le ⊢
    exact ((delegates i i.lt_succ_self _ hz fun a => (Nat.le_add_right ..).trans (le a)).twoParts
      (ih hN hf hA hρ (hz.add (hA.add (.const 1))) (fun a => by have := le a; omega) fun t lt => delegates t (by omega))
      (hN.const_mul _) (hN.const_mul _) hf (hρ.add ((hA.add (.const 1)).const_mul i)) (hρ.add hA)
      fun a => by omega).mono (fun a => by omega) fun _ => le_rfl

end NoAdvice
