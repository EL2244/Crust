import GraphIsomorphism.Groups.Copies

/-!
# Breaking the count into pieces (Lemma 6.4)

A quotient `A₅` cannot be spread over many blocks so that no one block reveals it. So the count is subadditive, over a
system of blocks and over a normal subgroup. In place of the paper's plain count `ℓ` we use its two properties: it is
at most the exponent of 3 or 5 in the order, and abelian quotients add nothing to it.
-/

noncomputable section

namespace GraphIsomorphism

open Subgroup

variable {A B : Type} [Group A] [Finite A] [Group B] {G H K L M S : Subgroup A} {ψ : PartialHom A A₅} {r : ℕ}

/-- If `K ⊴ L ⊴ H` and `K` maps onto `A₅`, then so does the intersection of the conjugates of `K`. -/
theorem PartialHom.Onto.onto_core (onto : ψ.Onto K) (hK : K ≤ L) (nK : L ≤ normalizer K) (hL : L ≤ H)
    (nL : H ≤ normalizer L) (hH : H ≤ ψ.domain) (hS : K ≤ S) : ψ.Onto (core S H) := by
  obtain ⟨R, le, hR, least⟩ := (onto.mono hK).exists_least A₅.perfect
  refine hR.mono fun g hg => ⟨hL (le hg), fun h hh => hS ?_⟩
  have mem (k : A) : k ∈ K.comap (MulAut.conj h).toMonoidHom ↔ h * k * h⁻¹ ∈ K := .rfl
  rw [le_normalizer_iff] at nK nL
  refine (mem g).1 (least _ (fun k hk => ?_) (le_normalizer_iff.2 fun l hl k hk => (mem _).2 ?_) (fun t => ?_) hg)
  · simpa [mul_assoc] using nL _ (H.inv_mem hh) _ (hK ((mem k).1 hk))
  · simpa [mul_assoc] using nK _ (nL h hh l hl) _ ((mem k).1 hk)
  · obtain ⟨s, hs⟩ := hH hh
    obtain ⟨k, hk, maps⟩ := onto (s * t * s⁻¹)
    exact ⟨h⁻¹ * k * h, (mem _).2 (by simpa [mul_assoc] using hk),
      by simpa [mul_assoc] using ψ.mul (ψ.mul (ψ.inv hs) maps) hs⟩

/-- A transitive pair can be intersected with a normal subgroup whose stabilizer still maps onto `A₅`. -/
theorem PartialHom.TransitiveAt.of_normal (hψ : ψ.TransitiveAt S H) (n : H ≤ normalizer K)
    (onto : ψ.Onto (H ⊓ K ⊓ S)) : ψ.TransitiveAt S (H ⊓ K) :=
  ⟨inf_le_left.trans hψ.le_domain, onto, ((onto.mono inf_le_left).kills_or_onto le_normalizer_core).resolve_right
    fun h => (h.onto_core core_le le_normalizer_core inf_le_left (le_normalizer_inf le_normalizer n) hψ.le_domain
      core_le_left).not_kills hψ.kills⟩

/-- **Lemma 6.4(b).** Here `M` is the stabilizer of a block. -/
theorem count_le_add (le : G ⊓ S ≤ M) : count S G ≤ count M G + count S (G ⊓ M) := by
  refine count_le (fun H => count M H + count S (H ⊓ M))
    (fun _ _ le _ => Nat.add_le_add (count_mono le) (count_mono (inf_le_inf_right _ le))) fun H hH ψ hψ => ?_
  have onto : ψ.Onto (H ⊓ M ⊓ S) := hψ.onto.mono fun g hg => ⟨⟨hg.1, le ⟨hH hg.1, hg.2⟩⟩, hg.2⟩
  rcases (hψ.onto.mono inf_le_left).kills_or_onto (le_normalizer_core (S := M)) with kills | kernel
  · -- The quotient shows in the way the blocks are permuted.
    exact Nat.add_lt_add_of_lt_of_le
      (PartialHom.TransitiveAt.count_lt ⟨hψ.le_domain, onto.mono inf_le_left, kills⟩ le_rfl)
      (count_mono (inf_le_inf_right _ inf_le_left))
  -- Otherwise the kernel on the blocks maps onto it, and by Lemma 5.1 it shows within the block.
  refine Nat.add_lt_add_of_le_of_lt (count_mono inf_le_left) (PartialHom.TransitiveAt.count_lt
    ⟨inf_le_left.trans hψ.le_domain, onto, ?_⟩ fun g hg => ⟨⟨hg.1.1, hg.2⟩, hg.1.2⟩)
  refine ((onto.mono inf_le_left).kills_or_onto le_normalizer_core).resolve_right fun h => ?_
  have n : core M H ≤ normalizer (core S (H ⊓ M)) := (le_inf core_le core_le_left).trans le_normalizer_core
  exact ((kernel.inf A₅.perfect h ((core_le.trans inf_le_left).trans le_normalizer_core) n).onto_core inf_le_left
    (le_normalizer_inf le_normalizer n) core_le le_normalizer_core hψ.le_domain
      (inf_le_right.trans core_le_left)).not_kills hψ.kills

/-- **Lemma 6.4(a)**, with the quotient measured by the exponent of a prime that divides the order of `A₅`. -/
theorem count_le_add_factorization [Finite B] (f : A →* B) (prime : r.Prime) (dvd : r ∣ 60) :
    count S G ≤ count S (G ⊓ f.ker) + (Nat.card ((G ⊓ S).map f)).factorization r := by
  have lagrange {H K : Subgroup B} (le : H ≤ K) : (Nat.card H).factorization r ≤ (Nat.card K).factorization r :=
    Nat.factorization_le_factorization_of_dvd_right (card_dvd_of_le le) Nat.card_pos.ne' Nat.card_pos.ne'
  have mono {H K : Subgroup A} (le : H ≤ K) :
      (Nat.card ((H ⊓ S).map f)).factorization r ≤ (Nat.card ((K ⊓ S).map f)).factorization r :=
    lagrange (map_mono (inf_le_inf_right _ le))
  refine count_le (fun H => count S (H ⊓ f.ker) + (Nat.card ((H ⊓ S).map f)).factorization r)
    (fun _ _ le _ => Nat.add_le_add (count_mono (inf_le_inf_right _ le)) (mono le)) fun H _ ψ hψ => ?_
  rcases hψ.onto.kills_or_onto (le_normalizer_inf (L := f.ker) le_normalizer le_normalizer_of_normal) with kills | onto
  · -- The pair passes to the quotient, whose order it divides by 60.
    refine Nat.add_lt_add_of_le_of_lt (count_mono (inf_le_inf_right _ inf_le_left)) ?_
    let χ := ψ.through (.total f) (H ⊓ S) kills
    have card := χ.card_image_mul_card_ker (H := (H ⊓ S).map f) fun _ ⟨g, hg, e⟩ =>
      let ⟨t, maps⟩ := hψ.le_domain hg.1
      ⟨t, g, hg, e, maps⟩
    have onto : χ.Onto ((H ⊓ S).map f) := fun t =>
      let ⟨g, hg, maps⟩ := hψ.onto t
      ⟨f g, ⟨g, hg, rfl⟩, g, hg, rfl, maps⟩
    rw [(eq_top_iff' (χ.image ((H ⊓ S).map f))).2 onto, card_top, A₅.card] at card
    have kernel : (H ⊓ ψ.ker ⊓ S).map f ≤ (H ⊓ S).map f ⊓ χ.ker := fun _ ⟨g, hg, e⟩ =>
      ⟨⟨g, ⟨hg.1.1, hg.2⟩, e⟩, g, ⟨hg.1.1, hg.2⟩, e, hg.1.2⟩
    have := lagrange kernel
    have := prime.factorization_pos_of_dvd (by decide) dvd
    rw [← card, Nat.factorization_mul (by decide) Nat.card_pos.ne', Finsupp.add_apply]
    omega
  · -- The pair passes to the kernel.
    exact Nat.add_lt_add_of_lt_of_le ((hψ.of_normal (K := f.ker) le_normalizer_of_normal
      (onto.mono fun g hg => ⟨⟨hg.1.1, hg.2⟩, hg.1.2⟩)).count_lt fun g hg => ⟨⟨hg.1.1, hg.2⟩, hg.1.2⟩)
        (mono inf_le_left)

/-- Abelian quotients do not count, so the count is attained in a perfect subgroup. -/
theorem exists_perfect (S G : Subgroup A) : ∃ H ≤ G, Group.IsPerfect H ∧ count S G ≤ count S H := by
  obtain ⟨K, le, full, least⟩ := exists_minimal_le_of_wellFoundedLT (count S G ≤ count S ·) G le_rfl
  refine ⟨K, le, isPerfect_iff.2 (K.commutator_le_self.antisymm (least (full.trans ?_) K.commutator_le_self)), full⟩
  refine (count_le (fun H => count S (H ⊓ ⁅K, K⁆)) (fun _ _ le _ => count_mono (inf_le_inf_right _ le))
    fun H hH ψ hψ => ?_).trans (count_mono inf_le_right)
  refine (hψ.of_normal (hH.trans (normalizer_commutator_ge_left K K)) ((hψ.onto.commutator A₅.perfect hψ.onto).mono
    fun g hg => ?_)).count_lt fun g hg => ⟨⟨hg.1.1, hg.2⟩, hg.1.2⟩
  have := commutator_le_self _ hg
  exact ⟨⟨this.1, commutator_mono (inf_le_left.trans hH) (inf_le_left.trans hH) hg⟩, this.2⟩

/-- A fixed point has no copies. -/
theorem count_eq_zero (le : G ≤ S) : count S G = 0 :=
  Nat.le_zero.1 <| count_le (fun _ => 0) (fun _ _ _ _ => le_rfl) fun _ hH _ hψ => absurd (hψ.kills.mono fun g hg =>
    ⟨hg, fun h hh => le (hH ((le_normalizer hh g).1 hg))⟩) (hψ.onto.mono inf_le_left).not_kills

/-- **Lemma 6.3(b).** The count is at most the exponent of 2, 3 or 5 in the order of the stabilizer. -/
theorem count_le_factorization (prime : r.Prime) (dvd : r ∣ 60) : count S G ≤ (Nat.card ↥(G ⊓ S)).factorization r := by
  have := count_le_add_factorization (S := S) (G := G) (.id A) prime dvd
  rwa [count_eq_zero (G := G ⊓ (MonoidHom.id A).ker) (by simp), Nat.zero_add, Subgroup.map_id] at this

theorem five_pow_count_le : 5 ^ count S G ≤ Nat.card G :=
  have prime : Nat.Prime 5 := by decide
  (Nat.le_of_dvd Nat.card_pos ((prime.pow_dvd_iff_le_factorization Nat.card_pos.ne').2
    (count_le_factorization prime (by decide)))).trans (card_le_of_le inf_le_left)

end GraphIsomorphism
