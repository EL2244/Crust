import GraphIsomorphism.Groups.Sections

/-!
# Counting copies of `A₅` (Definition 6.1)

The count `λ(G, p)` depends on the point only through its stabilizer `S`, so we work with `S`. A block is then a
subgroup above `S`. The paper splits a chain into two chains. Here the same is done by `count_le`: the count is at most
any monotone function that every transitive pair lowers.
-/

noncomputable section

namespace GraphIsomorphism

open MulAction PermGroups

/-- The alternating group on five points. -/
abbrev A₅ : Type := alternatingGroup (Fin 5)

instance : IsSimpleGroup A₅ := alternatingGroup.isSimpleGroup (by simp)

theorem A₅.perfect : commutator A₅ = ⊤ := commutator_alternatingGroup_eq_top (by simp)

theorem A₅.card : Nat.card A₅ = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

variable {A B X : Type} [Group A] [Group B] [MulAction A X] {G H K M N S : Subgroup A} {p : X}
  {ψ : PartialHom A A₅} {r : ℕ}

/-- The pair of `H` and the kernel of `ψ` is transitive at a point whose stabilizer is `S`. This is (6.2). -/
structure PartialHom.TransitiveAt (ψ : PartialHom A A₅) (S H : Subgroup A) : Prop where
  le_domain : H ≤ ψ.domain
  onto : ψ.Onto (H ⊓ S)
  kills : ψ.Kills (core S H)

theorem transitivePair_iff :
    TransitivePair p H N ↔ ∃ ψ : PartialHom A A₅, ψ.TransitiveAt (stabilizer A p) H ∧ N = H ⊓ ψ.ker := by
  constructor
  · rintro ⟨f, rfl, onto, kills⟩
    refine ⟨(PartialHom.total f).comp (.into H), ⟨fun g hg => ⟨_, ⟨g, hg⟩, rfl, rfl⟩, fun t => ?_, ?_⟩, ?_⟩
    · obtain ⟨h, fixes, e⟩ := onto t
      exact ⟨h, ⟨h.2, fixes⟩, h, rfl, e⟩
    · rintro g hg t ⟨h, rfl : h.1 = g, rfl : f h = t⟩
      exact kills h (mem_core_stabilizer.1 hg).2
    · exact Subgroup.ext fun g => ⟨fun ⟨h, one, e⟩ => ⟨e ▸ h.2, h, e, one⟩, fun ⟨_, h, e, one⟩ => ⟨h, one, e⟩⟩
  · rintro ⟨ψ, ⟨le, onto, kills⟩, rfl⟩
    obtain ⟨f, hf⟩ := ψ.exists_hom le
    refine ⟨f, Subgroup.ext fun g => ⟨fun hg => ⟨⟨g, hg.1⟩, ψ.unique (hf _) hg.2, rfl⟩, ?_⟩, fun t => ?_,
      fun h fixes => kills h (mem_core_stabilizer.2 ⟨h.2, fixes⟩) _ (hf h)⟩
    · rintro ⟨h, one : f h = 1, rfl⟩
      exact ⟨h.2, show ψ.Maps h 1 from one ▸ hf h⟩
    · obtain ⟨g, hg, maps⟩ := onto t
      exact ⟨⟨g, hg.1⟩, hg.2, ψ.unique (hf _) maps⟩

theorem HasChain.mono (h : HasChain p r H) (le : H ≤ G) : HasChain p r G := by
  cases r with
  | zero => trivial
  | succ r => exact let ⟨K, le', rest⟩ := h; ⟨K, le'.trans le, rest⟩

/-- `λ(G, p)` for a point `p` whose stabilizer is `S`. -/
def count (S G : Subgroup A) : ℕ := copies G (QuotientGroup.mk 1 : A ⧸ S)

theorem copies_eq_count : copies G p = count (stabilizer A p) G := by
  have same (r : ℕ) : ∀ G, HasChain p r G ↔ HasChain (A := A) (QuotientGroup.mk 1 : A ⧸ stabilizer A p) r G := by
    induction r with
    | zero => exact fun _ => .rfl
    | succ r ih => simp only [HasChain, transitivePair_iff, stabilizer_quotient, ih, implies_true]
  simp only [count, copies, same]

variable [Finite A]

theorem HasChain.le_card (h : HasChain p r G) : r ≤ Nat.card G := by
  induction r generalizing G with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    obtain ⟨H, le, N, pair, rest⟩ := h
    obtain ⟨ψ, hψ, rfl⟩ := transitivePair_iff.1 pair
    refine (ih rest).trans_lt (not_le.1 fun ge => hψ.onto.not_kills fun g hg t maps => ?_)
    exact ψ.unique maps ((Subgroup.eq_of_le_of_card_ge (inf_le_left.trans le) ge).ge (le hg.1)).2

theorem HasChain.le_copies (h : HasChain p r G) : r ≤ copies G p := le_csSup ⟨_, fun _ => HasChain.le_card⟩ h

theorem hasChain_copies (G : Subgroup A) (p : X) : HasChain p (copies G p) G :=
  Nat.sSup_mem (s := {r | HasChain p r G}) ⟨0, trivial⟩ ⟨_, fun _ => HasChain.le_card⟩

/-- Equation (6.3). -/
theorem copies_mono (le : H ≤ G) : copies H p ≤ copies G p := ((hasChain_copies H p).mono le).le_copies

/-- A transitive pair can be put in front of any chain. -/
theorem TransitivePair.copies_lt (h : TransitivePair p H N) : copies N p < copies H p :=
  HasChain.le_copies (r := copies N p + 1) ⟨H, le_rfl, N, h, hasChain_copies N p⟩

theorem count_mono (le : H ≤ G) : count S H ≤ count S G := copies_mono le

theorem PartialHom.TransitiveAt.count_lt (h : ψ.TransitiveAt S H) (le : N ≤ H ⊓ ψ.ker) : count S N < count S H :=
  (count_mono le).trans_lt (transitivePair_iff.2 ⟨ψ, by rwa [stabilizer_quotient], rfl⟩).copies_lt

/-- The first pair of a longest chain. -/
theorem exists_transitiveAt (h : count S G ≠ 0) :
    ∃ H ≤ G, ∃ ψ : PartialHom A A₅, ψ.TransitiveAt S H ∧ count S G ≤ count S (H ⊓ ψ.ker) + 1 := by
  obtain ⟨r, e⟩ := Nat.exists_eq_succ_of_ne_zero h
  obtain ⟨H, le, N, pair, rest⟩ : HasChain (QuotientGroup.mk 1 : A ⧸ S) r.succ G := by
    rw [← e]
    exact hasChain_copies G _
  obtain ⟨ψ, hψ, rfl⟩ := transitivePair_iff.1 pair
  exact ⟨H, le, ψ, by rwa [stabilizer_quotient] at hψ, e.trans_le (Nat.succ_le_succ rest.le_copies)⟩

/-- The count is at most any monotone function that every transitive pair lowers. -/
theorem count_le (f : Subgroup A → ℕ) (mono : ∀ H K, H ≤ K → K ≤ G → f H ≤ f K)
    (drop : ∀ H ≤ G, ∀ ψ : PartialHom A A₅, ψ.TransitiveAt S H → f (H ⊓ ψ.ker) < f H) : count S G ≤ f G := by
  by_contra! no
  obtain ⟨K, ⟨le, bad⟩, least⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun K => K ≤ G ∧ f K < count S K) f ⟨G, le_rfl, no⟩
  obtain ⟨H, le', ψ, hψ, first⟩ := exists_transitiveAt (S := S) (G := K) (by omega)
  have := drop H (le'.trans le) ψ hψ
  have := mono H K le' le
  have := least (j := H ⊓ ψ.ker) ⟨inf_le_left.trans (le'.trans le), by omega⟩
  omega

/-- The count is carried along a homomorphism under which the stabilizers correspond. -/
theorem count_le_count_image [Finite B] (φ : PartialHom A B) {S' : Subgroup B} (le : G ≤ φ.domain)
    (correspond : ∀ g ∈ G, ∀ b, φ.Maps g b → (b ∈ S' ↔ g ∈ S)) : count S G ≤ count S' (φ.image G) := by
  refine count_le (fun H => count S' (φ.image H)) (fun _ _ le _ => count_mono (PartialHom.image_mono le))
    fun H le' ψ hψ => ?_
  have in_core {g b} (hg : g ∈ H) (maps : φ.Maps g b) (hb : b ∈ core S' (φ.image H)) : g ∈ core S H :=
    ⟨hg, fun h hh =>
      let ⟨c, maps'⟩ := le (le' hh)
      (correspond _ (le' ((Subgroup.le_normalizer hh g).1 hg)) _ (φ.mul (φ.mul maps' maps) (φ.inv maps'))).1
        (hb.2 c ⟨h, hh, maps'⟩)⟩
  refine PartialHom.TransitiveAt.count_lt
    (ψ := ψ.through φ H (hψ.kills.mono fun g hg => in_core hg.1 hg.2 (Subgroup.one_mem _))) ⟨?_, fun t => ?_, ?_⟩ ?_
  · exact fun b ⟨g, hg, maps⟩ => let ⟨t, ht⟩ := hψ.le_domain hg; ⟨t, g, hg, maps, ht⟩
  · obtain ⟨g, hg, ht⟩ := hψ.onto t
    obtain ⟨b, maps⟩ := le (le' hg.1)
    exact ⟨b, ⟨⟨g, hg.1, maps⟩, (correspond g (le' hg.1) b maps).2 hg.2⟩, g, hg.1, maps, ht⟩
  · exact fun b hb t ⟨g, hg, maps, ht⟩ => hψ.kills g (in_core hg maps hb) t ht
  · exact fun b ⟨g, hg, maps⟩ => ⟨⟨g, hg.1, maps⟩, g, hg.1, maps, hg.2⟩

/-- The count is the same at all points of an orbit. -/
theorem copies_smul {g : A} (hg : g ∈ G) (p : X) : copies G (g • p) = copies G p := by
  have le {g : A} (hg : g ∈ G) (p : X) : copies G p ≤ copies G (g • p) := by
    rw [copies_eq_count, copies_eq_count]
    refine (count_le_count_image (.total (MulAut.conj g).toMonoidHom) (fun _ _ => ⟨_, rfl⟩) ?_).trans (count_mono ?_)
    · rintro h - b (rfl : g * h * g⁻¹ = b)
      simp [mem_stabilizer_iff, mul_smul]
    · rintro b ⟨h, hh, rfl : g * h * g⁻¹ = b⟩
      exact (Subgroup.le_normalizer hg h).1 hh
  exact le_antisymm (by simpa using le (G.inv_mem hg) (g • p)) (le hg p)

end GraphIsomorphism
