import GraphIsomorphism.Groups.Affine
import GraphIsomorphism.Groups.Socle

/-!
# An orbit has only logarithmically many copies of `A₅` to lose (Theorem 6.2)

By subadditivity only primitive groups need an argument, and each further system of blocks saves one. In a primitive
group that is not affine, a minimal normal subgroup is a product of `r` simple groups. Permuting the factors adds at
most `r / 4` copies, and their outer automorphisms add none. But the factors give a chain of at least `r / 2` systems of
blocks, which more than makes up for that. This one argument replaces the cases of the O'Nan–Scott theorem.
-/

noncomputable section

namespace GraphIsomorphism

open Subgroup PermGroups

variable {P : Type} [Group P] {G H M N C S : Subgroup P} {𝒯 : Finset (Subgroup P)} {n s : ℕ}

/-- The bound `λ ≤ 2 log m - 1` for the orbit of `H`, of length `m ≥ 2`, through a point whose stabilizer is `S`. -/
def ChainBound (S H : Subgroup P) : Prop := ¬H ≤ S → 2 ^ (count S H + 1) ≤ S.relIndex H ^ 2

/-- The group is a primitive permutation group, in which `S` is the stabilizer of a point. -/
structure PrimitiveAt (S : Subgroup P) : Prop where
  faithful : S.normalCore = ⊥
  maximal : IsCoatom S

/-- `N` is transitive on the cosets of `S`. -/
def Supplements (N S : Subgroup P) : Prop := ∀ g, ∃ k ∈ N, k⁻¹ * g ∈ S

/-- A nontrivial normal subgroup of a primitive group is transitive. -/
theorem PrimitiveAt.supplements (h : PrimitiveAt S) (normal : N.Normal) (ne : N ≠ ⊥) : Supplements N S := fun g =>
  have moves : ¬N ≤ S := by rwa [← normal_le_normalCore, h.faithful, le_bot_iff]
  exists_of_mem_sup le_normalizer_of_normal ((h.maximal.2 _ (left_lt_sup.2 moves)).ge (mem_top g))

/-- The centralizer of a transitive group is semiregular. -/
theorem PrimitiveAt.eq_one (h : PrimitiveAt S) (hN : Supplements N S) {x : P} (hx : x ∈ S)
    (central : x ∈ centralizer N) : x = 1 :=
  mem_bot.1 <| h.faithful.le fun g => by
    obtain ⟨k, hk, hs⟩ := hN g⁻¹
    have := S.mul_mem (S.mul_mem (S.inv_mem hs) hx) hs
    rw [mul_inv_rev, inv_inv, inv_inv, mul_assoc g, central k hk] at this
    simpa [mul_assoc] using this

variable [Finite P]

theorem Supplements.index_le (h : Supplements N S) : S.index ≤ Nat.card N :=
  Nat.card_le_card_of_surjective (fun k : N => (QuotientGroup.mk k.1 : P ⧸ S)) <| QuotientGroup.forall_mk.2 fun g =>
    let ⟨k, hk, hs⟩ := h g
    ⟨⟨k, hk⟩, QuotientGroup.eq.2 hs⟩

theorem PrimitiveAt.card_le (h : PrimitiveAt S) (hN : Supplements N S) (le : C ≤ centralizer N) :
    Nat.card C ≤ S.index :=
  Nat.card_le_card_of_injective (fun k : C => (QuotientGroup.mk k.1 : P ⧸ S)) fun x y e =>
    Subtype.ext (inv_mul_eq_one.1 (h.eq_one hN (QuotientGroup.eq.1 e) (le (C.mul_mem (C.inv_mem x.2) y.2))))

/-- Each system of blocks saves one. -/
theorem ChainBound.step (h : ChainBound M G) (above : G ⊓ S ≤ M) (le : M ≤ G) (proper : ¬G ≤ M)
    (block : 2 ^ (count S M + s) ≤ S.relIndex M ^ 2) : 2 ^ (count S G + (s + 1)) ≤ S.relIndex G ^ 2 := by
  have split := count_le_add above
  rw [inf_eq_right.2 le] at split
  have same : S ⊓ G = S ⊓ M := Subgroup.ext fun g => ⟨fun h => ⟨h.1, above ⟨h.2, h.1⟩⟩, fun h => ⟨h.1, le h.2⟩⟩
  rw [← inf_relIndex_right, same, ← relIndex_mul_relIndex _ M G inf_le_right le, inf_relIndex_right, Nat.mul_pow]
  refine le_trans ?_ (Nat.mul_le_mul block (h proper))
  rw [← pow_add]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- In an abelian normal subgroup, the elements of some prime order generate a normal subgroup of prime power order. -/
theorem exists_normal_of_prime_power_order (normal : N.Normal) (abelian : N ≤ centralizer N) (ne : N ≠ ⊥) :
    ∃ Q ≤ N, Q.Normal ∧ Q ≠ ⊥ ∧ ∃ q e : ℕ, q.Prime ∧ Nat.card Q = q ^ e := by
  obtain ⟨q, prime, dvd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.1 ne)
  have := Fact.mk prime
  obtain ⟨x, order⟩ := exists_prime_orderOf_dvd_card' q dvd
  let Q : Subgroup P :=
    { carrier := {g | g ∈ N ∧ g ^ q = 1}
      one_mem' := ⟨N.one_mem, one_pow q⟩
      mul_mem' := fun {g k} hg hk => ⟨N.mul_mem hg.1 hk.1, by
        rw [Commute.mul_pow (abelian hk.1 g hg.1), hg.2, hk.2, one_mul]⟩
      inv_mem' := fun hg => ⟨N.inv_mem hg.1, by rw [inv_pow, hg.2, inv_one]⟩ }
  have normal' : Q.Normal := ⟨fun k hk g => ⟨normal.conj_mem k hk.1 g, by rw [conj_pow, hk.2, mul_one, mul_inv_cancel]⟩⟩
  have ne' : Q ≠ ⊥ := fun e => prime.ne_one (order.symm.trans (orderOf_eq_one_iff.2 (Subtype.ext
    (mem_bot.1 (e.le ⟨x.2, congrArg Subtype.val (order ▸ pow_orderOf_eq_one x : x ^ q = 1)⟩)))))
  obtain ⟨e, card⟩ := (IsPGroup.iff_card (p := q) (G := Q)).1 fun g => ⟨1, Subtype.ext (by simpa using g.2.2)⟩
  exact ⟨Q, fun _ h => h.1, normal', ne', q, e, prime, card⟩

/-- A primitive group with an abelian normal subgroup is affine: the stabilizer acts faithfully, by conjugation, on a
regular subgroup of prime power order. -/
theorem PrimitiveAt.bound_of_abelian (h : PrimitiveAt S) (normal : N.Normal) (abelian : N ≤ centralizer N)
    (ne : N ≠ ⊥) : 2 ^ (count S ⊤ + 1) ≤ S.index ^ 2 := by
  obtain ⟨Q, le, normal', ne', q, e, prime, card⟩ := exists_normal_of_prime_power_order normal abelian ne
  let _ : MulDistribMulAction P Q := .compHom Q (MulAut.conjNormal (H := Q))
  have transitive := h.supplements normal' ne'
  refine (two_pow_count_le_of_affine prime card (by rintro rfl; exact ne' (card_eq_one.1 card))
    fun g hg fixes => ?_).trans
    (Nat.pow_le_pow_left (h.card_le (C := Q) transitive fun k hk l hl => abelian (le hk) l (le hl)) 2)
  exact h.eq_one transitive hg fun k hk => (mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (fixes ⟨k, hk⟩))).symm

/-- Adjoin the factors to the stabilizer one by one. Those that enlarge it, which form `J`, give a chain of blocks. -/
theorem SimpleFactors.exists_chain (h : SimpleFactors 𝒯 n) (ih : ∀ M H, H ≤ 𝒯.sup id → ChainBound M H)
    (I : Finset (Subgroup P)) (sub : I ⊆ 𝒯) : ∃ J ⊆ I, ∃ M, M = (𝒯.sup id ⊓ S) ⊔ J.sup id ∧ I.sup id ≤ M ∧
      2 ^ (count S M + J.card) ≤ S.relIndex M ^ 2 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun _ h => h, 𝒯.sup id ⊓ S, by simp, by simp, ?_⟩
    rw [count_eq_zero inf_le_right, relIndex_eq_one.2 inf_le_right]
    simp
  | insert T I other ih' =>
    obtain ⟨hT, sub⟩ := Finset.insert_subset_iff.1 sub
    obtain ⟨J, hJ, M, e, all, bound⟩ := ih' sub
    rw [Finset.sup_insert]
    by_cases old : T ≤ M
    · exact ⟨J, hJ.trans (Finset.subset_insert ..), M, e, sup_le old all, bound⟩
    have le : T ⊔ M ≤ 𝒯.sup id :=
      sup_le (Finset.le_sup (f := id) hT) (e.trans_le (sup_le inf_le_left (Finset.sup_mono (hJ.trans sub))))
    refine ⟨insert T J, Finset.insert_subset_insert T hJ, T ⊔ M, by rw [e, Finset.sup_insert, sup_left_comm, id],
      sup_le_sup_left all T, ?_⟩
    rw [Finset.card_insert_of_notMem fun mem => other (hJ mem)]
    exact (ih M _ le).step ((inf_le_inf_right S le).trans (le_sup_left.trans e.ge)) le_sup_right
      (fun le => old (le_sup_left.trans le)) bound

/-- Permuting the `r` factors adds fewer than `r / 4` copies, and their outer automorphisms add none. -/
theorem SimpleFactors.count_le_inner (factors : SimpleFactors 𝒯 n) (schreier : Schreier) (S : Subgroup P) :
    ∃ v, 4 * v < 𝒯.card ∧ count S ⊤ ≤ count S (𝒯.sup id ⊔ centralizer (𝒯.sup id : Subgroup P)) + v := by
  classical
  obtain ⟨f, each⟩ := factors.exists_perm
  obtain ⟨H, le, perfect, full⟩ := exists_perfect S (⊤ ⊓ f.ker)
  have five : Nat.Prime 5 := by decide
  have := Fact.mk five
  refine ⟨_, sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := 5) factors.nonempty.card_ne_zero,
    (count_le_add_factorization f five (by decide)).trans (Nat.add_le_add (full.trans (count_mono ?_)) ?_)⟩
  · exact factors.le_sup_centralizer schreier fun T hT => (le.trans inf_le_right).trans (each T hT)
  · rw [← Nat.factorization_def _ five, ← Nat.card_eq_finsetCard, ← Nat.card_perm]
    exact Nat.factorization_le_factorization_of_dvd_right (card_subgroup_dvd_card _) Nat.card_pos.ne' Nat.card_pos.ne'

/-- A primitive group with a nonabelian minimal normal subgroup. -/
theorem PrimitiveAt.bound_of_factors (h : PrimitiveAt S) (schreier : Schreier) (factors : SimpleFactors 𝒯 n)
    (ih : ∀ M H, H ≤ 𝒯.sup id → ChainBound M H) : 2 ^ (count S ⊤ + 1) ≤ S.index ^ 2 := by
  classical
  have normal := normal_sup factors.conjugate_mem
  have card := factors.card_sup fun _ h => h
  have some := factors.nonempty.card_pos
  have two : 2 ≤ n := by
    obtain ⟨T, hT⟩ := factors.nonempty
    have := factors.simple T hT
    exact factors.card_eq T hT ▸ Finite.one_lt_card
  have transitive := h.supplements normal fun e => (Nat.one_lt_pow some.ne' two).ne' (card.symm.trans (card_eq_one.2 e))
  obtain ⟨v, few, inner⟩ := factors.count_le_inner schreier S
  by_cases trivial : centralizer (𝒯.sup id : Subgroup P) = (⊥ : Subgroup P)
  · obtain ⟨J, sub, M, rfl, all, bound⟩ := factors.exists_chain (S := S) ih 𝒯 fun _ h => h
    -- The factors in `J` are transitive, so the others are semiregular and cannot be more.
    have enough : Supplements (J.sup id) S := fun g => by
      obtain ⟨k, hk, hs⟩ := transitive g
      obtain ⟨l, hl, hs'⟩ := exists_of_mem_sup (inf_le_left.trans (factors.sup_le_normalizer sub)) (all hk)
      exact ⟨l, hl, by simpa [mul_assoc] using S.mul_mem hs'.2 hs⟩
    have half := (h.card_le enough (C := (𝒯 \ J).sup id) (Finset.sup_le fun T hT => le_centralizer_iff.1
      (factors.sup_le_centralizer sub (Finset.mem_sdiff.1 hT).1 (Finset.mem_sdiff.1 hT).2))).trans enough.index_le
    rw [factors.card_sup sub, factors.card_sup Finset.sdiff_subset, Nat.pow_le_pow_iff_right two] at half
    have := Finset.card_sdiff_add_card_eq_card sub
    rw [trivial, sup_bot_eq] at inner
    have := count_mono (S := S) all
    exact (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans (bound.trans (Nat.pow_le_pow_left relIndex_le_index 2))
  · -- The product and its centralizer are both regular, so the order settles the matter.
    have regular := h.card_le (h.supplements inferInstance trivial) (le_centralizer_iff.1 le_rfl)
    have bottom := (Nat.pow_le_pow_left (by decide : 2 * 2 ≤ 5) _).trans ((five_pow_count_le (S := S)).trans
      ((card_sup_le (centralizer_le_normalizer _)).trans (Nat.mul_le_mul regular (h.card_le transitive le_rfl))))
    rw [Nat.mul_pow, Nat.mul_self_le_mul_self_iff] at bottom
    rw [Nat.pow_two]
    refine le_trans ?_ (Nat.mul_le_mul bottom ((Nat.pow_le_pow_left two _).trans (card.ge.trans regular)))
    rw [← pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- In a simple group, a longest chain starts at a proper subgroup. -/
theorem chainBound_of_simple (simple : ∀ N : Subgroup P, N.Normal → N = ⊥ ∨ N = ⊤) (ih : ∀ H, H ≠ ⊤ → ChainBound S H) :
    ChainBound S ⊤ := fun proper => by
  rw [relIndex_top_right]
  by_cases zero : count S ⊤ = 0
  · rw [zero]
    exact (one_lt_index_of_ne_top (mt top_le_iff.2 proper)).trans_le (Nat.le_self_pow (by decide) _)
  obtain ⟨H, -, ψ, hψ, first⟩ := exists_transitiveAt zero
  have lt := hψ.count_lt le_rfl
  refine (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans ((ih H ?_ fun le => ?_).trans
    (Nat.pow_le_pow_left relIndex_le_index 2))
  · rintro rfl
    rcases simple ψ.ker ⟨fun k hk g => let ⟨_, maps⟩ := hψ.le_domain (mem_top g)
      show ψ.Maps _ 1 by simpa using ψ.mul (ψ.mul maps hk) (ψ.inv maps)⟩ with e | e
    · refine proper fun g hg => ?_
      obtain ⟨t, maps⟩ := hψ.le_domain hg
      obtain ⟨k, hk, maps'⟩ := hψ.onto t
      exact inv_mul_eq_one.1 (mem_bot.1 (e.le (show ψ.Maps (k⁻¹ * g) 1 by simpa using ψ.mul (ψ.inv maps') maps))) ▸ hk.2
    · exact hψ.onto.not_kills fun g hg t maps => ψ.unique maps (e.ge hg.1)
  · exact absurd (count_eq_zero le) (by omega)

theorem ChainBound.of_subgroupOf (h : ChainBound (S.subgroupOf H) ⊤) : ChainBound S H := fun proper => by
  refine le_trans (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ ?_))
    ((h fun le => proper fun g hg => le (mem_top ⟨g, hg⟩)).trans_eq (by rw [relIndex_top_right]; rfl))
  exact (count_le_count_image (.into H) (fun g hg => ⟨⟨g, hg⟩, rfl⟩) (by rintro g - k (rfl : k.1 = g); rfl)).trans
    (count_mono le_top)

theorem ChainBound.of_quotient [N.Normal] (le : N ≤ S) (h : ChainBound (S.map (QuotientGroup.mk' N)) ⊤) :
    ChainBound S ⊤ := fun proper => by
  have ker := (QuotientGroup.ker_mk' N).trans_le le
  have mem (g : P) : QuotientGroup.mk' N g ∈ S.map (QuotientGroup.mk' N) ↔ g ∈ S := by
    rw [← mem_comap, comap_map_eq_self ker]
  have bound := h fun le => proper fun g _ => (mem g).1 (le trivial)
  rw [relIndex_top_right] at bound ⊢
  rw [index_map_eq S (QuotientGroup.mk'_surjective N) ker] at bound
  refine le_trans (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ ?_)) bound
  exact (count_le_count_image (.total (QuotientGroup.mk' N)) (fun g _ => ⟨_, rfl⟩)
    fun g _ b (e : QuotientGroup.mk' N g = b) => e ▸ mem g).trans (count_mono le_top)

/-- Theorem 6.2 for the action on the cosets of `S`, by induction on the order of the group and then on the degree. -/
theorem chainBound (schreier : Schreier) (S : Subgroup P) : ChainBound S ⊤ := by
  induction order : Nat.card P using Nat.strong_induction_on generalizing P with | _ n smaller => ?_
  subst order
  have ih (M H : Subgroup P) (ne : H ≠ ⊤) : ChainBound M H :=
    .of_subgroupOf (smaller _ (H.card_le_card_group.lt_of_ne (mt H.eq_top_of_card_eq ne)) _ rfl)
  induction degree : S.index using Nat.strong_induction_on generalizing S with | _ m fewer => ?_
  subst degree
  -- We may assume that the action is faithful,
  by_cases! faithful : S.normalCore ≠ ⊥
  · refine .of_quotient S.normalCore_le (smaller _ ?_ _ rfl)
    rw [card_eq_card_quotient_mul_card_subgroup S.normalCore]
    exact lt_mul_right Nat.card_pos ((one_lt_card_iff_ne_bot _).2 faithful)
  -- that it is primitive,
  by_cases! maximal : ∃ M, S < M ∧ M ≠ ⊤
  · obtain ⟨M, above, below⟩ := maximal
    exact fun _ => (Nat.pow_le_pow_right Nat.two_pos (by omega)).trans ((fewer _ (index_strictAnti above) M rfl).step
      (inf_le_right.trans above.le) le_top (mt top_le_iff.1 below) (ih S M below above.not_ge))
  -- and that the group is not simple.
  by_cases simple : ∀ N : Subgroup P, N.Normal → N = ⊥ ∨ N = ⊤
  · exact chainBound_of_simple simple (ih S)
  simp only [not_forall, not_or] at simple
  obtain ⟨K, normal, above, below⟩ := simple
  intro proper
  have primitive : PrimitiveAt S := ⟨faithful, mt top_le_iff.2 proper, maximal⟩
  rw [relIndex_top_right]
  by_cases semisimple : ∀ Z : Subgroup P, Z.Normal → Z ≤ centralizer Z → Z = ⊥
  · obtain ⟨𝒯, n, factors, le⟩ := exists_simpleFactors semisimple normal above
    exact primitive.bound_of_factors schreier factors fun M H hH => ih M H (ne_top_of_le_ne_top below (hH.trans le))
  · simp only [not_forall] at semisimple
    obtain ⟨Z, normal, abelian, ne⟩ := semisimple
    exact primitive.bound_of_abelian normal abelian ne

/-- **Theorem 6.2.** On an orbit of at most `n` points, `λ ≤ 2 log n - 1`. -/
theorem two_pow_copies_le (schreier : Schreier) {X : Type} [MulAction P X] [Fintype X] (G : Subgroup P) (p : X)
    (two : 2 ≤ n) (le : (orb G p).card ≤ n) : 2 ^ (copies G p + 1) ≤ n ^ 2 := by
  rw [copies_eq_count]
  by_cases fixed : G ≤ MulAction.stabilizer P p
  · rw [count_eq_zero fixed]
    exact two.trans (Nat.le_self_pow (by decide) _)
  refine ((chainBound schreier _).of_subgroupOf fixed).trans (Nat.pow_le_pow_left (le_trans (le_of_eq ?_) le) 2)
  rw [← Set.ncard_coe_finset, coe_orb]
  exact MulAction.index_stabilizer G p

end GraphIsomorphism
