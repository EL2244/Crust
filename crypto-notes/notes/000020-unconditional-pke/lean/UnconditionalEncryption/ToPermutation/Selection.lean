import UnconditionalEncryption.Definitions
import Shared.Probability.Basic
import Shared.LinearAlgebra.Binomial

/-!
# Many addresses are distinct (Lemma 14.6, Steps 1 and 2)

Here `Q` is the set of all look-ups of one word length, `group q` is the database to which `q` refers, and `a q` is its address.
The *active* look-ups are those that occur in a given parity of the cells. If they are a constant fraction of all look-ups,
then with overwhelming probability one can select among them `t` lists of `2 ^ w` that all read different words.
-/

noncomputable section
namespace UnconditionalEncryption.ToPermutation
open Finset Function

variable {Γ Q : Type} (group : Q → Γ) (active : Finset Q) {t v w g : ℕ}

/-- Where the look-up `q` reads: a database, and an address in it. -/
def location (a : Q → Str v) (q : Q) : Γ × Str v := (group q, a q)

/-- The two look-ups read the same word. The classes of this relation are the paper's classes. -/
def Collide (a : Q → Str v) (q q' : Q) : Prop := location group a q = location group a q'

/-- A selection of `t` lists of `2 ^ w` active look-ups. Each list stays in one group, and no two of the look-ups collide.
This depends on the addresses only through the relation `collide`. -/
structure IsSelection (collide : Q → Q → Prop) (select : Fin t × Str w → Q) : Prop where
  mem : ∀ i, select i ∈ active
  group_eq : ∀ ι j j', group (select (ι, j)) = group (select (ι, j'))
  distinct : ∀ i i', collide (select i) (select i') → i = i'

variable [DecidableEq Γ]

/-- The active look-ups of the group `γ`. -/
def activeIn (γ : Γ) : Finset Q := active.filter fun q => group q = γ

/-- The addresses that they read. -/
def addressesIn (a : Q → Str v) (γ : Γ) : Finset (Str v) := (activeIn group active γ).image a

/-- A selection exists if `t` groups read `2 ^ w` different addresses each. -/
theorem exists_isSelection {a : Q → Str v} {B : Finset Γ} (many : t ≤ B.card)
    (spread : ∀ γ ∈ B, 2 ^ w ≤ (addressesIn group active a γ).card) :
    ∃ select : Fin t × Str w → Q, IsSelection group active (Collide group a) select := by
  obtain ⟨γ⟩ : Nonempty (Fin t ↪ B) := Embedding.nonempty_of_card_le (by simpa using many)
  have address (ι : Fin t) : Str w ↪ addressesIn group active a (γ ι) :=
    (Embedding.nonempty_of_card_le (by simpa using spread _ (γ ι).2)).some
  have (i : Fin t × Str w) : ∃ q ∈ active, group q = γ i.1 ∧ a q = address i.1 i.2 := by
    obtain ⟨q, mem, eq⟩ := mem_image.1 (address i.1 i.2).2
    exact ⟨q, (mem_filter.1 mem).1, (mem_filter.1 mem).2, eq⟩
  choose select mem group_eq address_eq using this
  refine ⟨select, mem, fun ι j j' => (group_eq (ι, j)).trans (group_eq (ι, j')).symm, ?_⟩
  rintro ⟨ι, j⟩ ⟨ι', j'⟩ collide
  obtain ⟨sameGroup, sameAddress⟩ := Prod.mk.inj collide
  rw [group_eq, group_eq] at sameGroup
  obtain rfl : ι = ι' := γ.injective (Subtype.ext sameGroup)
  rw [address_eq, address_eq] at sameAddress
  exact congrArg _ ((address ι).injective (Subtype.ext sameAddress))

/-- **Step 1.** A group has at most `2 ^ g · M` active look-ups, and on average at least `4M`. So a fraction `2 / 2 ^ g` of the
groups have at least `2M`. -/
theorem many_busy_groups [Fintype Γ] {M : ℕ} (pos : 0 < M) (groups : Fintype.card Γ = 2 ^ g * t)
    (perGroup : ∀ γ, (activeIn group active γ).card ≤ 2 ^ g * M) (many : 4 * M * Fintype.card Γ ≤ active.card) :
    2 * t ≤ (univ.filter fun γ => 2 * M ≤ (activeIn group active γ).card).card := by
  set busy := univ.filter fun γ => 2 * M ≤ (activeIn group active γ).card
  have count : 4 * M * Fintype.card Γ ≤ busy.card * (2 ^ g * M) + Fintype.card Γ * (2 * M) :=
    calc 4 * M * Fintype.card Γ ≤ ∑ γ, (activeIn group active γ).card :=
          many.trans (card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)).le
      _ ≤ ∑ γ, ((if 2 * M ≤ (activeIn group active γ).card then 2 ^ g * M else 0) + 2 * M) :=
          sum_le_sum fun γ _ => by have := perGroup γ; split_ifs <;> omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]; rfl
  rw [groups] at count
  exact Nat.le_of_mul_le_mul_right (c := 2 ^ g * M) (by linarith) (by positivity)

variable [Fintype Q]

/-- An address falls into a given set of `2 ^ w` addresses with probability `2⁻ᵍ`, independently of the others. -/
theorem pr_confined_le {B : Finset Γ} (busy : ∀ γ ∈ B, 2 * 2 ^ w ≤ (activeIn group active γ).card)
    {allowed : B → Finset (Str (w + g))} (small : ∀ γ, (allowed γ).card = 2 ^ w) :
    ((unif (Q → Str (w + g))).pr fun a => ∀ γ : B, addressesIn group active a γ ⊆ allowed γ) ≤
      (1 / 2 ^ g) ^ (B.card * (2 * 2 ^ w)) := by
  set involved := active.filter fun q => group q ∈ B
  have many : B.card * (2 * 2 ^ w) ≤ involved.card := by
    rw [card_eq_sum_card_fiberwise (f := group) (s := involved) (t := B) fun q mem => (mem_filter.1 mem).2]
    refine card_nsmul_le_sum B _ _ fun γ mem => (busy γ mem).trans (card_le_card fun q hq => ?_)
    obtain ⟨isActive, rfl⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨mem_filter.2 ⟨isActive, mem⟩, rfl⟩
  calc _ ≤ (unif (Q → Str (w + g))).pr fun a => ∀ q ∈ involved, ∀ mem : group q ∈ B, a q ∈ allowed ⟨_, mem⟩ :=
        Law.pr_mono _ fun a confined q hq mem =>
          confined ⟨_, mem⟩ (mem_image_of_mem a (mem_filter.2 ⟨(mem_filter.1 hq).1, rfl⟩))
    _ = ∏ q ∈ involved, (unif (Str (w + g))).pr fun b => ∀ mem : group q ∈ B, b ∈ allowed ⟨_, mem⟩ := by
        rw [unif_fun]
        exact Law.pr_pi_forall_mem _ involved fun q b => ∀ mem : group q ∈ B, b ∈ allowed ⟨_, mem⟩
    _ = ∏ _q ∈ involved, (1 / 2 ^ g : ℝ) := prod_congr rfl fun q hq => by
        have mem := (mem_filter.1 hq).2
        rw [Law.pr_congr _ (F := (· ∈ allowed ⟨_, mem⟩)) fun b => ⟨fun h => h mem, fun h _ => h⟩, pr_unif_mem, small]
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
        rw [pow_add]
        field_simp
    _ ≤ _ := by
        rw [prod_const]
        exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)) many

theorem choose_addresses_le (w g : ℕ) : ((2 ^ (w + g)).choose (2 ^ w) : ℝ) ≤ (4 * 2 ^ g) ^ 2 ^ w := by
  refine (Nat.choose_le_exp_mul_div_pow _ _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have e_le : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
  calc Real.exp 1 * (2 ^ (w + g) : ℕ) / (2 ^ w : ℕ) = Real.exp 1 * 2 ^ g := by push_cast; rw [pow_add]; field_simp
    _ ≤ 4 * 2 ^ g := by gcongr

/-- It is unlikely that all the busy groups in `B` read few addresses: take a union bound over the sets that they read. -/
theorem pr_all_concentrated_le (long : 4 ≤ g) {B : Finset Γ} (busy : ∀ γ ∈ B, 2 * 2 ^ w ≤ (activeIn group active γ).card) :
    ((unif (Q → Str (w + g))).pr fun a => ∀ γ ∈ B, (addressesIn group active a γ).card ≤ 2 ^ w) ≤
      (1 / 4) ^ (B.card * 2 ^ w) := by
  set choices := Fintype.piFinset fun _ : B => (univ : Finset (Str (w + g))).powersetCard (2 ^ w)
  have count : (choices.card : ℝ) ≤ ((4 * 2 ^ g) ^ 2 ^ w) ^ B.card := by
    simpa [choices] using pow_le_pow_left₀ (Nat.cast_nonneg _) (choose_addresses_le w g) B.card
  have sixteen_le : (16 : ℝ) ≤ 2 ^ g := le_trans (by norm_num) (pow_le_pow_right₀ one_le_two long)
  calc _ ≤ (unif (Q → Str (w + g))).pr fun a => ∃ allowed ∈ choices, ∀ γ : B, addressesIn group active a γ ⊆ allowed γ := by
        refine Law.pr_mono _ fun a few => ?_
        have fits : 2 ^ w ≤ Fintype.card (Str (w + g)) := by simpa using Nat.pow_le_pow_right two_pos (Nat.le_add_right w g)
        choose allowed subset small using fun γ : B => exists_superset_card_eq (few γ γ.2) fits
        exact ⟨allowed, Fintype.mem_piFinset.2 fun γ => mem_powersetCard.2 ⟨subset_univ _, small γ⟩, subset⟩
    _ ≤ choices.card * (1 / 2 ^ g) ^ (B.card * (2 * 2 ^ w)) :=
        Law.pr_exists_mem_le_card_mul _ _ fun allowed mem =>
          pr_confined_le group active busy fun γ => (mem_powersetCard.1 (Fintype.mem_piFinset.1 mem γ)).2
    _ ≤ ((4 * 2 ^ g) ^ 2 ^ w) ^ B.card * (1 / 2 ^ g) ^ (B.card * (2 * 2 ^ w)) := by gcongr
    _ = (4 * 2 ^ g * (1 / 2 ^ g) ^ 2) ^ (B.card * 2 ^ w) := by
        rw [mul_pow (4 * 2 ^ g), ← pow_mul', ← pow_mul, mul_left_comm B.card]
    _ ≤ (1 / 4) ^ (B.card * 2 ^ w) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [show (4 * 2 ^ g * (1 / 2 ^ g) ^ 2 : ℝ) = 4 / 2 ^ g by field_simp, div_le_iff₀ (by positivity)]
        linarith

/-- **Step 2.** If there is no selection, then `t` of the `2t` busy groups read few addresses. -/
theorem pr_no_selection_le [Fintype Γ] (long : 4 ≤ g) (short : g ≤ w) (groups : Fintype.card Γ = 2 ^ g * t)
    (perGroup : ∀ γ, (activeIn group active γ).card ≤ 2 ^ g * 2 ^ w) (many : 4 * 2 ^ w * Fintype.card Γ ≤ active.card) :
    ((unif (Q → Str (w + g))).pr fun a =>
      ¬∃ select : Fin t × Str w → Q, IsSelection group active (Collide group a) select) ≤ 1 / 2 ^ (t * 2 ^ w) := by
  have manyBusy := many_busy_groups group active (Nat.two_pow_pos w) groups perGroup many
  set busy := univ.filter fun γ => 2 * 2 ^ w ≤ (activeIn group active γ).card
  have count : (busy.powersetCard t).card ≤ 2 ^ (t * 2 ^ w) := by
    rw [card_powersetCard]
    refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos ((card_le_univ _).trans ?_))
    rw [groups, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos short)
  calc _ ≤ (unif (Q → Str (w + g))).pr fun a =>
          ∃ B ∈ busy.powersetCard t, ∀ γ ∈ B, (addressesIn group active a γ).card ≤ 2 ^ w := by
        refine Law.pr_mono _ fun a none => ?_
        have fewSpread : ¬t ≤ (busy.filter fun γ => 2 ^ w ≤ (addressesIn group active a γ).card).card := fun h =>
          none (exists_isSelection group active h fun γ mem => (mem_filter.1 mem).2)
        have total := card_filter_add_card_filter_not (s := busy) fun γ => 2 ^ w ≤ (addressesIn group active a γ).card
        obtain ⟨B, subset, size⟩ := exists_subset_card_eq (n := t)
          (s := busy.filter fun γ => ¬2 ^ w ≤ (addressesIn group active a γ).card) (by omega)
        exact ⟨B, mem_powersetCard.2 ⟨subset.trans (filter_subset _ _), size⟩,
          fun γ mem => (not_le.1 (mem_filter.1 (subset mem)).2).le⟩
    _ ≤ (busy.powersetCard t).card * (1 / 4) ^ (t * 2 ^ w) := by
        refine Law.pr_exists_mem_le_card_mul _ _ fun B mem => ?_
        obtain ⟨subset, size⟩ := mem_powersetCard.1 mem
        rw [← size]
        exact pr_all_concentrated_le group active long fun γ mem => (mem_filter.1 (subset mem)).2
    _ ≤ 2 ^ (t * 2 ^ w) * (1 / 4) ^ (t * 2 ^ w) := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = 1 / 2 ^ (t * 2 ^ w) := by rw [← mul_pow, ← one_div_pow]; norm_num

end UnconditionalEncryption.ToPermutation
