import LearningDnf.Identity.Merge
import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
import ThreeXors.Pads.TwoPartDecomposition.SeparatingTwoStrings

/-! # A merge of 2^j pointers

In *Three XORs*, two bilinear maps B and B' make a referee (`IsFRef`) if any function of a pointer t and of some blocks
u can be split between the referee and players who each miss one block. The referee is shown only w + B t u and w' k +
B' (u k) (t, w), for offsets w and w' that the players know. Here each pointer gets a team of blocks, and the strings
for all pointers are added up. The other pointers then supply the offsets. We repeat the construction in order to record
that the digest is linear. -/

noncomputable section
namespace LearningDnf.Identity
open Pke Finset Function

variable {I J K L L' : Type} (B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2))
  (B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)) {j : ℕ}

/-- The bits of the blocks that belong to pointer g. -/
def teamBits (y : V j × K → J → F2) (g : V j) : K × J → F2 := fun p => y (g, p.1) p.2

/-- One linear digest determines, for every pointer c, the referee's strings for c, with offsets that ignore the team of
c. -/
theorem exists_digest (j : ℕ) : ∃ digest : (V j × K → J → F2) → (V j → I → F2) →ₗ[F2] L ⊕ K × Option (Fin j) × L' → F2,
    ∀ c, ∃ decode : (L ⊕ K × Option (Fin j) × L' → F2) → (L → F2) × (K → L' → F2),
    ∀ x, ∃ offset : (V j × K → J → F2) → (L → F2) × (K → L' → F2), (∀ k, Ignores (c, k) offset) ∧
      ∀ y, decode (digest y x) = ((offset y).1 + B (x c) (teamBits y c),
        fun k => (offset y).2 k + B' (y (c, k)) (Sum.elim (x c) (offset y).1)) := by
  classical
  -- The weights keep all summands (c, h), and cancel the summands (g, c) with g ≠ c.
  obtain ⟨co, ev, own, other⟩ := LocalGenerators.exists_theta j
  let part (x : V j → I → F2) (y : V j × K → J → F2) (g h : V j) : I ⊕ L → F2 :=
    if g = h then Sum.elim (x g) 0 else Sum.elim 0 (B (x h) (teamBits y h))
  let Z (x : V j → I → F2) (y : V j × K → J → F2) (k : K) (o : Option (Fin j)) : L' → F2 :=
    ∑ g, ∑ h, co g h o • B' (y (g, k)) (part x y g h)
  let digest (y : V j × K → J → F2) (x : V j → I → F2) : L ⊕ K × Option (Fin j) × L' → F2 :=
    Sum.elim (∑ h, B (x h) (teamBits y h)) fun p => Z x y p.1 p.2.1 p.2.2
  have additive (y x x') : digest y (x + x') = digest y x + digest y x' := by
    have part_add (g h : V j) : part (x + x') y g h = part x y g h + part x' y g h := by
      funext p
      by_cases e : g = h <;> cases p <;> simp [part, e]
    funext p
    cases p <;> simp [digest, Z, part_add, mul_add, sum_add_distrib]
  refine ⟨fun y => (AddMonoidHom.mk' (digest y) (additive y)).toZModLinearMap 2, fun c =>
    ⟨fun d => (fun l => d (.inl l), fun k => ∑ o, ev c o • fun l => d (.inr (k, o, l))), fun x =>
    ⟨fun y => (∑ h ∈ univ.erase c, B (x h) (teamBits y h),
      fun k => ∑ g ∈ univ.erase c, ∑ h ∈ univ.erase c, (∑ o, ev c o * co g h o) • B' (y (g, k)) (part x y g h)),
    fun k y y' same => ?_, fun y => Prod.ext (sum_erase_add _ _ (mem_univ c)).symm (funext fun k => ?_)⟩⟩⟩
  · have blocks (h : V j) (ne : h ≠ c) (k' : K) : y (h, k') = y' (h, k') := same _ fun e => ne (Prod.mk.inj e).1
    have teams (h : V j) (ne : h ≠ c) : teamBits y h = teamBits y' h := funext fun p => by simp only [teamBits, blocks h ne]
    refine Prod.ext (sum_congr rfl fun h hh => by rw [teams h (ne_of_mem_erase hh)])
      (funext fun k' => sum_congr rfl fun g hg => sum_congr rfl fun h hh => ?_)
    simp only [part, blocks g (ne_of_mem_erase hg), teams h (ne_of_mem_erase hh)]
  · have parts : ∑ h, part x y c h = Sum.elim (x c) (∑ h ∈ univ.erase c, B (x h) (teamBits y h)) := by
      rw [← sum_erase_add _ _ (mem_univ c), sum_congr rfl fun h hh => ite_eq_right (ne_of_mem_erase hh).symm]
      funext p
      cases p <;> simp [part, Finset.sum_apply]
    have expand : ∑ o, ev c o • Z x y k o = ∑ g, ∑ h, (∑ o, ev c o * co g h o) • B' (y (g, k)) (part x y g h) := by
      simp only [Z, smul_sum, sum_smul, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_comm
    refine expand.trans ((sum_erase_add _ _ (mem_univ c)).symm.trans (congrArg₂ (· + ·) (sum_congr rfl fun g hg => ?_) ?_))
    · rw [← sum_erase_add _ _ (mem_univ c), other c g (ne_of_mem_erase hg), zero_smul, add_zero]
    · simp only [own, one_smul]
      rw [← map_sum, parts]

variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] {B B'} {ρ a : ℕ}

/-- The monomials of degree at most ρ. -/
abbrev Small (I : Type) (ρ : ℕ) : Type := {E : Finset I // #E ≤ ρ}

theorem sum_small {F : Finset I → F2} (large : ∀ E, ρ < #E → F E = 0) : ∑ E, F E = ∑ E : Small I ρ, F E.1 :=
  (sum_filter_of_ne fun E _ nonzero => not_lt.1 (mt (large E) nonzero)).symm.trans (sum_subtype _ (by simp) F)

/-- If there are at most 2^a such monomials, then each reads at most a bits. -/
theorem exists_bits_of_small (few : Fintype.card (Small I ρ) ≤ 2 ^ a) (E : Small I ρ) :
    ∃ (π : (I → F2) →ₗ[F2] V a) (g : V a → F2), ∀ t, g (π t) = monom E.1 t := by
  classical
  have subsets : Fintype.card (Finset E.1) ≤ Fintype.card (Small I ρ) := Fintype.card_le_of_injective
    (fun F => ⟨F.image Subtype.val, card_image_le.trans ((card_le_univ F).trans (by simpa using E.2))⟩)
    fun F F' e => Finset.ext fun i => by simpa using congrArg (i.1 ∈ ·.1) e
  have short : #E.1 ≤ a := (Nat.pow_le_pow_iff_right one_lt_two).1 (by simpa [Fintype.card_finset] using subsets.trans few)
  obtain ⟨pack, unpack, inverse⟩ := exists_packing (E.1 → F2) (m := a) (by simpa using short)
  refine ⟨pack ∘ₗ .funLeft F2 F2 Subtype.val, fun v => ∏ i, unpack v i, fun t => ?_⟩
  simp only [LinearMap.comp_apply, inverse]
  exact prod_coe_sort E.1 t

/-- A referee gives a merge of 2^j pointers. The extra bits of a piece are those of the monomial that multiplies it. -/
theorem merge_of_referee [Nonempty K] (referee : LookupMatrices.IsFRef ρ B B') (few : Fintype.card (Small I ρ) ≤ 2 ^ a)
    (few' : Fintype.card (Small J ρ) ≤ 2 ^ a) (pos : 0 < j) :
    Nonempty (Merge (V j) (I → F2) (V j × K) (J → F2) (L ⊕ K × Option (Fin j) × L' → F2) (j + a)) := by
  classical
  obtain ⟨digest, decodes⟩ := exists_digest B B' j
  choose π g reads using exists_bits_of_small (few.trans (two_pow_le (Nat.le_add_left a j)))
  refine ⟨{
    Piece := V j × Small I ρ
    nonempty := ⟨0, ∅, by simp⟩
    few := by rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul (by simp) few
    digest
    extra i _ := π i.2 ∘ₗ .proj i.1
    remainders :=
      { carrier := {ψ | ∃ h : V j × K → Small J ρ → (V j × K → J → F2) → F2,
          (∀ b E, Ignores b (h b E)) ∧ ∀ y, ψ y = ∑ b, ∑ E : Small J ρ, monom E.1 (y b) * h b E y}
        zero_mem' := ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun _ => by simp⟩
        add_mem' := ?add
        smul_mem' := ?smul }
    cylinders := ?cylinders
    serves := ?serves }⟩
  case add =>
    rintro ψ ψ' ⟨h, blind, e⟩ ⟨h', blind', e'⟩
    exact ⟨fun b E y => h b E y + h' b E y, fun b E y y' same =>
      congrArg₂ (· + ·) (blind b E same) (blind' b E same),
      fun y => by simp only [Pi.add_apply, e, e', mul_add, sum_add_distrib]⟩
  case smul =>
    rintro c ψ ⟨h, blind, e⟩
    exact ⟨fun b E y => c * h b E y, fun b E y y' same => congrArg (c * ·) (blind b E same),
      fun y => by simp only [Pi.smul_apply, smul_eq_mul, e, mul_sum, mul_left_comm c]⟩
  case cylinders =>
    rintro ψ ⟨h, blind, e⟩
    -- A monomial in one block ignores the blocks of every other team.
    have elsewhere (b : V j × K) (E : Small J ρ) : Ignores (b.1 + 1, b.2) fun y : V j × K → J → F2 => monom E.1 (y b) :=
      fun y y' same => congrArg _ (same b fun e => by simpa using congrArg (·.1 ⟨0, pos⟩) e)
    refine ((IsCylinderSum.sum univ fun b _ => IsCylinderSum.sum univ fun E _ =>
      (IsCylinderSum.of_ignores (elsewhere b E)).mul (.of_ignores (blind b E))).congr e).mono ?_
    rw [card_univ, card_univ, mul_one, mul_one]
    exact Nat.mul_le_mul_left _ (few'.trans (two_pow_le (Nat.le_add_left ..)))
  case serves =>
    intro c S
    obtain ⟨decode, decodes⟩ := decodes c
    let rest (y : V j × K → J → F2) : V j × K → J → F2 := fun b => if b.1 = c then 0 else y b
    choose Φ₀ Φ₁ large₀ large₁ split using fun s : V j × K → J → F2 =>
      referee fun t u => S t fun b => if b.1 = c then fun r => u (b.2, r) else s b
    refine ⟨fun i y e d => if i.1 = c then g i.2 e * Φ₀ (rest y) i.2.1 (teamBits y c) (decode d).1 (decode d).2 else 0,
      fun x => ?_⟩
    obtain ⟨offset, blind, decoded⟩ := decodes x
    refine ⟨fun b E y => if b.1 = c then
      Φ₁ (rest y) b.2 E.1 (x c) (offset y).1 (offset y).2 fun p => if p.1 = b.2 then 0 else teamBits y c p else 0, ?_,
        fun y => ?_⟩
    · rintro ⟨c', k⟩ E y y' same
      refine ite_congr rfl ?_ fun _ => rfl
      rintro (rfl : c' = c)
      have others : rest y = rest y' := funext fun b => ite_congr rfl (fun _ => rfl) fun ne => same b fun e => ne (e ▸ rfl)
      rw [others, blind k same]
      exact congrArg _ (funext fun p => ite_congr rfl (fun _ => rfl) fun ne =>
        congrFun (same (c', p.1) fun e => ne (Prod.mk.inj e).2) p.2)
    · have whole : (fun b : V j × K => if b.1 = c then fun r => teamBits y c (b.2, r) else rest y b) = y := funext fun b => by
        obtain ⟨c', k⟩ := b
        by_cases e : c' = c <;> simp [rest, teamBits, e]
      have e := split (rest y) (x c) (teamBits y c) (offset y).1 (offset y).2
      beta_reduce at e ⊢
      rw [whole, sum_small (ρ := ρ) fun E hE => by rw [large₀ _ E hE]; exact mul_zero _] at e
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single c (fun c' _ ne => by simp [ne]) (absurd (mem_univ c)),
        sum_eq_single c (fun c' _ ne => by simp [ne]) (absurd (mem_univ c)), e]
      simp only [ite_true, LinearMap.comp_apply, LinearMap.proj_apply, reads, decoded]
      refine (add_add_cancel_middle _ _).trans (sum_congr rfl fun k _ => sum_small fun E hE => ?_)
      rw [large₁ _ k E hE]
      exact mul_zero _

end LearningDnf.Identity
