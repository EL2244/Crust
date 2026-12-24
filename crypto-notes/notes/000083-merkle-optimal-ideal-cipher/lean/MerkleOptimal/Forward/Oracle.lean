import MerkleOptimal.Oracles.Finishing
import MerkleOptimal.Forward.Domination
import MerkleOptimal.Forward.Weights

/-!
# Permutations with forward queries only

An entry now answers one query, and the overlap of different entries is not tracked (Section 12). Eve reads the `small`
tables before she starts, and every other table has at least `N₀ = 32 m / γ` entries, where `m = Q_A Q_B`. So two views
with no common entry are at most `1 / (1 - ρ)` times as likely as under independence, with `ρ = γ / 16`. A collision
gets the weight `p = γ / (15 m)`, which is the paper's upper bound on its own `p`.
-/

noncomputable section
namespace MerkleOptimal
open Finset
open scoped Classical

variable {X Y Key : Type} {Block : Key → Type}

/-- The forward query that an entry answers. -/
@[simp] def queryOf : Entry X Y Block → X ⊕ Σ κ, Block κ
  | .inl f => .inl f.1
  | .inr f => .inr ⟨f.1, f.2.1⟩

/-- The value of an entry. Only entries of one permutation can have the same value. -/
@[simp] def valueOf : Entry X Y Block → (X × Y) ⊕ Σ κ, Block κ
  | .inl f => .inl f
  | .inr f => .inr ⟨f.1, f.2.2⟩

/-- The table of a function and some permutations. -/
def forwardTable (s : Sample X Y Block) : Table fun f : Entry X Y Block => {queryOf f} where
  entry
    | .inl x => .inl (x, s.1 x)
    | .inr ⟨κ, x⟩ => .inr ⟨κ, x, s.2 κ x⟩
  mem_answers := by rintro (x | ⟨κ, x⟩) <;> simp
  entry_eq := by rintro (x | ⟨κ, x⟩) <;> simp

theorem forward_respectsKeys : RespectsKeys (fun _ x => x) fun f : Entry X Y Block => {queryOf f} :=
  ⟨by rintro (f | f) <;> simp, by simp⟩

theorem exists_of_collide {f g : Entry X Y Block} (ne : f ≠ g) (collide : valueOf f = valueOf g) :
    ∃ κ x x' y, x ≠ x' ∧ f = .inr ⟨κ, x, y⟩ ∧ g = .inr ⟨κ, x', y⟩ := by
  obtain f | ⟨κ, x, y⟩ := f <;> obtain g | ⟨κ', x', y'⟩ := g <;> cases collide
  exacts [absurd rfl ne, ⟨κ, x, x', y, by simpa using ne, rfl, rfl⟩]

variable [Fintype X] [Fintype Y] [Fintype Key] [∀ κ, Fintype (Block κ)]
variable (Block) (answer : X → Law Y) (small : Finset Key)

/-- A random oracle and permutations with forward queries only, as a table of entries. -/
def forwardOracle : Oracle (X ⊕ Σ κ, Block κ) (Entry X Y Block) :=
  .simple queryOf ((samples Block answer).map forwardTable) (finish (fun _ x => x) small) subset_finish finish_mono

namespace forwardOracle

theorem β_eq : (forwardOracle Block answer small).β = 1 := rfl

theorem relabeling :
    Relabeling (together (Law.pi answer) (forwardOnly Block)) (forwardOracle Block answer small).world := by
  refine ⟨_, samples Block answer, fun s => Sum.map s.1 fun ⟨κ, x⟩ => ⟨κ, s.2 κ x⟩, fun s => (forwardTable s).entry,
    rfl, rfl, fun q => ⟨q, fun _ _ => ?_⟩, fun q => ⟨q, fun _ _ => ?_⟩⟩ <;>
  obtain x | ⟨κ, x⟩ := q <;> simp [forwardTable]

theorem pr_eq (F : Finset (Entry X Y Block)) : (forwardOracle Block answer small).pr F = prEntries answer F := by
  refine (samples Block answer).pr_congr (E := fun s => F ⊆ (forwardTable s).entries) fun s =>
    forall₂_congr fun f _ => ?_
  rw [Table.mem_entries]
  constructor
  · rintro ⟨x | ⟨κ, x⟩, rfl⟩ <;> rfl
  · obtain ⟨x, y⟩ | ⟨κ, x, y⟩ := f <;> rintro (rfl : _ = y)
    exacts [⟨.inl x, rfl⟩, ⟨.inr ⟨κ, x⟩, rfl⟩]

theorem prGiven_eq (P F : Finset (Entry X Y Block)) :
    (forwardOracle Block answer small).prGiven P F = prEntriesGiven answer P F := by
  rw [Oracle.prGiven, pr_eq, pr_eq, prEntriesGiven]

theorem card_read_le (Z) (h : Table (forwardOracle Block answer small).answers) :
    #((forwardOracle Block answer small).read Z h) ≤ ∑ κ ∈ small, Fintype.card (Block κ) + 2 * #Z :=
  forward_respectsKeys.card_image_finish_le h Z

variable {Block small} {N₀ : ℝ} (large : ∀ κ ∉ small, N₀ ≤ Fintype.card (Block κ))
include large

/-- Disjoint sets of entries are at most `1 / (1 - y)` times as likely as under independence, where every pair of
entries adds `2 / N₀` to `y`. -/
theorem nearlyIndependent (pos : 0 < N₀) {F G : Finset (Entry X Y Block)} (different : Disjoint F G) :
    (forwardOracle Block answer small).NearlyIndependent F G (1 - #F * #G * (2 / N₀)) := by
  rintro Z h _ rfl new
  have half κ := forward_respectsKeys.less_than_half h (κ := κ) (subset_union_left.trans new)
  simp only [prGiven_eq]
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) (prEntriesGiven_nonneg _ _ _))
    (prEntriesGiven_union_le answer different fun κ nonempty => (half κ nonempty).2)
  calc _ ≤ ∑ κ, #(keyPart κ F) * #G * (2 / N₀) := sum_le_sum fun κ _ => by
        obtain empty | nonempty := (keyPart κ F).eq_empty_or_nonempty
        · simp [empty]
        grw [card_keyPart_le κ G, ← large κ (half κ nonempty).1]
    _ ≤ _ := by grw [← sum_mul, ← sum_mul, ← Nat.cast_sum, sum_card_keyPart_le F]

/-- Collisions can be planted with any weight `p ≥ 1 / (N₀ / 2 - n)`, if each party asks at most `n` queries. -/
def planting {p n : ℝ} (nonneg : 0 ≤ p) (room : 1 ≤ p * (N₀ / 2 - n)) :
    Planting (forwardOracle Block answer small) ((X × Y) ⊕ Σ κ, Block κ) p n where
  p_nonneg := nonneg
  query := queryOf
  value := valueOf
  answers_eq _ := rfl
  entry_ext f g query value := by_contra fun ne => by
    obtain ⟨κ, x, x', y, different, rfl, rfl⟩ := exists_of_collide ne value
    simp [different] at query
  injOn_value G possible f hf g hg collide := by_contra fun ne => by
    obtain ⟨κ, x, x', y, different, rfl, rfl⟩ := exists_of_collide ne collide
    exact possible <| (pr_eq _ _ _ G).trans <| Law.pr_eq_zero _ fun s holds =>
      different ((s.2 κ).injective (Eq.trans (holds _ hf) (Eq.symm (holds _ hg))))
  Λ G := prHash answer G.toLeft * ∏ κ, permWeight p (keyPart κ G)
  Λ_eq_pr h G sub injective := by
    rw [pr_eq, prEntries_eq]
    refine congrArg _ (prod_congr rfl fun κ _ => permWeight_eq_prPerm fun f hf g hg => ⟨fun same => ?_, fun same => ?_⟩)
    · rw [forward_respectsKeys.injOn_fst h sub hf hg same]
    · obtain rfl : f = g := by simpa using injective (mem_keyPart.1 hf) (mem_keyPart.1 hg) (by simpa using same)
      rfl
  Λ_eq_mul G f hf g hg ne collide := by
    obtain ⟨κ, x, x', y, different, rfl, rfl⟩ := exists_of_collide ne collide
    have hash : (G.erase (.inr ⟨κ, x', y⟩)).toLeft = G.toLeft := by ext; simp
    have same : keyPart κ (G.erase (.inr ⟨κ, x', y⟩)) = (keyPart κ G).erase (x', y) := by ext; simp
    have other κ' (mem : κ' ∈ univ.erase κ) : keyPart κ' (G.erase (.inr ⟨κ, x', y⟩)) = keyPart κ' G := by
      ext; simp [ne_of_mem_erase mem]
    simp +contextual only [← mul_prod_erase univ _ (mem_univ κ), hash, same, other]
    rw [permWeight_eq_mul (mem_keyPart.2 hf) (mem_keyPart.2 hg) (by simpa) rfl]
    ring
  le_Λ Z h P F G read new few free := by
    have apart {f g} (hf : f ∈ F) (hg : g ∈ G) : queryOf f ≠ queryOf g := disjoint_iff_ne.1 free
      _ (mem_biUnion.2 ⟨f, hf, mem_singleton_self _⟩) _ (mem_biUnion.2 ⟨g, hg, mem_singleton_self _⟩)
    rw [pr_eq, prGiven_eq, prEntries_eq, prEntriesGiven_eq, mul_mul_mul_comm, ← prod_mul_distrib]
    simp only [toLeft_union, keyPart_union]
    rw [prHash_mul_prHashGiven answer _ fun f hf g hg => by simpa using apart (mem_toLeft.1 hf) (mem_toLeft.1 hg)]
    refine mul_le_mul_of_nonneg_left ?_ (Law.pr_nonneg _ _)
    refine prod_le_prod₀ (fun _ _ => mul_nonneg (Law.pr_nonneg _ _) (prPermGiven_nonneg _ _)) fun κ _ => ?_
    refine le_permWeight nonneg subset_union_left (disjoint_right.2 fun g hg old => ?_) fun nonempty => ?_
    · simp only [mem_union, mem_keyPart] at hg old
      exact old.elim (mem_sdiff.1 (new hg)).2 fun hf => apart hf hg rfl
    · subst read
      have ⟨notSmall, half⟩ := forward_respectsKeys.less_than_half h new nonempty
      have half : 2 * (#(keyPart κ ((forwardOracle Block answer small).read Z h)) : ℝ) < Fintype.card (Block κ) :=
        mod_cast half
      have part : (#(keyPart κ G) : ℝ) ≤ #G := Nat.cast_le.2 (card_keyPart_le κ G)
      exact room.trans (mul_le_mul_of_nonneg_left (by linarith [large κ notSmall]) nonneg)

/-- **Lemma 12.1 (planted collisions).** There is a sandwich whose lower measure leaves out a share `γ / 16` of the
real executions, and whose upper measure adds imaginary ones of total mass at most `0.069 γ`. -/
theorem planted_collisions {C M K : Type} [Fintype C] (S : Stepwise (forwardOracle Block answer small) C M K) {γ : ℝ}
    (pos : 0 < γ) (le_one : γ ≤ 1) (size : N₀ = 32 * S.pairs / γ) :
    ∃ upper, S.Sandwich (fun e => (1 - γ / 16) * S.law.mass e) upper ∧
      ∑ e, (upper e - S.law.mass e) ≤ 69 / 1000 * γ := by
  have m := one_pos.trans_le S.one_le_pairs
  have N₀pos : 0 < N₀ := by rw [size]; positivity
  have nearly F G (different : Disjoint F G) (few : #F * #G ≤ S.pairs) :
      (forwardOracle Block answer small).NearlyIndependent F G (1 - γ / 16) := by
    refine (nearlyIndependent answer large N₀pos different).mono (sub_le_sub_left ?_ 1)
    exact (mul_le_mul_of_nonneg_right few (by positivity)).trans_eq (by rw [size]; field_simp; ring)
  have room : 1 ≤ γ / 15 / S.pairs * (N₀ / 2 - S.pairs) :=
    le_of_le_of_eq (b := (16 - γ) / 15) (by linarith) (by rw [size]; field_simp; ring)
  let Pl := planting answer large (by positivity) room
  refine ⟨_, Pl.sandwich S S.budget_le_pairs (by positivity) (by linarith) nearly, ?_⟩
  have total := Pl.sum_Ω_le S S.T
  rw [div_mul_cancel₀ _ m.ne'] at total
  have estimate : Real.exp (γ / 15) ≤ 1 + 69 / 1000 * γ :=
    (Real.exp_le_two_add_div_two_sub (by positivity) (by linarith)).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith))
  rw [sum_sub_distrib, Law.sum_mass]
  linarith

/-- Lemma 12.1, as the attack uses it: the mass that counts as failed from the start. -/
theorem exists_sandwich {C M K : Type} [Fintype C] (S : Stepwise (forwardOracle Block answer small) C M K) {γ : ℝ}
    (pos : 0 < γ) (le_one : γ ≤ 1) (size : N₀ = 32 * S.pairs / γ) :
    ∃ lower upper, S.Sandwich lower upper ∧ ∑ e, (upper e - lower e) ≤ γ / 16 + 69 / 1000 * γ := by
  obtain ⟨upper, sandwich, added⟩ := planted_collisions answer large S pos le_one size
  refine ⟨_, _, sandwich, ?_⟩
  rw [sum_sub_distrib, Law.sum_mass] at added
  rw [sum_sub_distrib, ← mul_sum, Law.sum_mass]
  linarith

end forwardOracle
end MerkleOptimal
