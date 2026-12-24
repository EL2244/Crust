import NikeParties.Definitions
import NikeParties.Basic.Product

/-!
# A finite part of the ideal key exchange

An algorithm can reach only the private keys up to some length `L`. So we argue about that finite part of the table,
whose values are uniform and independent. No bound depends on `L`, and `Basic/Infinite` carries the bounds over to the
whole table.
-/

noncomputable section

namespace NikeParties

/-- The strings of `n` bits. -/
def words (n : ℕ) : Finset Word := Finset.univ.image fun bits : Fin n → Bool => List.ofFn bits

/-- For each `n ≤ L`, the private keys of `n` bits and the sets of at most `k` public keys of `3n` bits. -/
def points (k L : ℕ) : Finset Point :=
  (Finset.range (L + 1)).biUnion fun n =>
    (words n).image .g ∪ ((words (3 * n)).powerset.filter (·.card ≤ k)).image .f

/-- The ideal key exchange with private keys of up to `L` bits. Any other point has the empty string as its value. -/
def randomTable (k L : ℕ) : Law Table :=
  (Law.pi fun p : points k L => randomWord (p.val.width k)).map fun value p =>
    if h : p ∈ points k L then value ⟨p, h⟩ else []

variable {k L n : ℕ} {w : Word} {p : Point}

@[simp] theorem mem_words : w ∈ words n ↔ w.length = n := by
  simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => by simp [← h], by rintro rfl; exact ⟨w.get, List.ofFn_get w⟩⟩

@[simp] theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  rw [words, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

@[simp] theorem mem_support_randomWord : w ∈ (randomWord n).support ↔ w.length = n := by
  rw [← mem_words, randomWord, mem_support_law]
  simp [words]

theorem mass_randomWord (n : ℕ) (w : Word) : (randomWord n).mass w = if w.length = n then 1 / 2 ^ n else 0 := by
  split_ifs with h
  · obtain ⟨bits, rfl⟩ := mem_support_law.1 (mem_support_randomWord.2 h)
    rw [randomWord, law, Law.mass_map_of_injective _ List.ofFn_injective, mass_unif]
    simp
  · exact Law.mass_eq_zero (mt mem_support_randomWord.1 h)

@[simp] theorem g_mem_points {x : Word} : .g x ∈ points k L ↔ x.length ≤ L := by
  simp [points, Nat.lt_succ_iff]

@[simp] theorem f_mem_points {Y : Finset Word} :
    .f Y ∈ points k L ↔ ∃ n ≤ L, (∀ y ∈ Y, y.length = 3 * n) ∧ Y.card ≤ k := by
  simp [points, Nat.lt_succ_iff, Finset.subset_iff]

theorem width_f {Y : Finset Word} (h : .f Y ∈ points k L) (hw : w ∈ Y) : (Point.f Y).width k = w.length / 3 := by
  obtain ⟨n, -, same, few⟩ := f_mem_points.1 h
  have sup : Y.sup List.length / 3 = n := by rw [Finset.sup_congr rfl same, Finset.sup_const ⟨w, hw⟩]; omega
  rw [Point.width, sup, ite_eq_left ⟨few, same⟩, same w hw]
  omega

theorem width_eq_zero (h : ∀ L, p ∉ points k L) : p.width k = 0 := by
  obtain x | Y := p
  · exact (h _ (g_mem_points.2 le_rfl)).elim
  · exact ite_eq_right fun ⟨few, same⟩ => h _ (f_mem_points.2 ⟨_, le_rfl, same, few⟩)

open Classical in
theorem mass_randomTable (T : Table) : (randomTable k L).mass T =
    if ∀ p, p ∉ points k L → T p = [] then ∏ p : points k L, (randomWord (p.val.width k)).mass (T p) else 0 := by
  rw [randomTable, Law.mass_map]
  split_ifs with blank
  · rw [← Law.mass_pi (fun p : points k L => randomWord (p.val.width k)) fun p => T p]
    refine Law.pr_congr _ fun value => ⟨fun h => funext fun p => ?_, fun h => funext fun p => ?_⟩
    · simp only [← h, p.2, dite_true]
    · by_cases hp : p ∈ points k L <;> simp only [hp, h, dite_true, dite_false, blank, not_false_eq_true]
  · exact Law.pr_eq_zero _ fun value h => blank fun p hp => by simp only [← h, hp, dite_false]

theorem isProduct_randomTable (k L : ℕ) : IsProduct (randomTable k L) := fun S T T' => by
  classical
  simp only [mass_randomTable, ite_zero_mul_ite_zero, ← Finset.prod_mul_distrib]
  refine if_congr (forall_splice_iff (fun p (w : Word) => p ∉ points k L → w = []) S T T')
    (Finset.prod_congr rfl fun p _ => ?_) rfl
  by_cases h : p.val ∈ S <;> simp [h, mul_comm]

theorem randomTable_map_apply (h : p ∈ points k L) : (randomTable k L).map (· p) = randomWord (p.width k) := by
  simp only [randomTable, Law.map_map, h, dite_true]
  exact Law.pi_map_apply (fun p : points k L => randomWord (p.val.width k)) ⟨p, h⟩

theorem mem_support_randomTable {T : Table} :
    T ∈ (randomTable k L).support ↔ (∀ p, p ∉ points k L → T p = []) ∧ ∀ p ∈ points k L, (T p).length = p.width k := by
  classical
  rw [Law.mem_support, mass_randomTable, ite_ne_right_iff, Finset.prod_ne_zero_iff]
  simp only [← Law.mem_support, mem_support_randomWord, Finset.mem_univ, true_imp_iff, Subtype.forall]

end NikeParties
