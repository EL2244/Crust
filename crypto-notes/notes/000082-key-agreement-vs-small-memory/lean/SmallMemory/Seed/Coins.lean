import SmallMemory.Protocol
import SmallMemory.Seed.SometimesRecurse
import Shared.Probability.Triangular
import Shared.Probability.Coupling

/-!
# The coins that Bob takes from the hash

For a fixed seed, Bob's coins are values of a uniform function at distinct inputs. So they are independent, and they are uniform
but for the round keys, which are slightly biased by their reduction modulo `M`.
-/

noncomputable section
namespace SmallMemory.Seed
open Finset Complexity Cryptography SwapOrNot

/-! ## Different parts of a uniform function are independent -/

section
variable {X Y α β : Type} [Finite X] [Finite Y] [Nonempty Y]

theorem indep_of_dependsOn (region : Set X) {f : (X → Y) → α} {g : (X → Y) → β} (inside : DependsOn f region)
    (outside : DependsOn g regionᶜ) : (law fun H => (f H, g H)) = (law f).prod (law g) := by
  simp only [law, unif_fun]
  exact Law.indep_pi_of_disjoint _ (· ∈ region) inside outside

/-- The same for many regions, which are told apart by a label. -/
theorem mutuallyIndep_of_dependsOn {k : ℕ} {A : Fin k → Type} (label : X → ℕ) {f : ∀ i, (X → Y) → A i}
    (reads : ∀ i : Fin k, DependsOn (f i) {x | label x = i}) : (law fun H i => f i H) = Law.pi fun i => law (f i) := by
  refine Law.ext_mass fun a => ?_
  have (s : Finset (Fin k)) : ((unif (X → Y)).pr fun H => ∀ i ∈ s, f i H = a i) = ∏ i ∈ s, (law (f i)).mass (a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have indep : (unif (X → Y)).Indep (f i) fun H => ∀ j ∈ s, f j H = a j :=
        indep_of_dependsOn _ (reads i) fun H H' same => propext <| forall₂_congr fun j hj => by
          rw [reads j fun x hx => same x fun hx' => hi (Fin.ext (hx.symm.trans hx') ▸ hj)]
      simp only [forall_mem_insert, prod_insert hi, ← ih]
      exact indep.pr_and (· = a i) id
  rw [Law.mass_pi, ← this]
  exact Law.pr_congr (unif (X → Y)) fun H => by simp [funext_iff]

end

/-- A uniform number below `K`, reduced modulo `M`, is within `M / K` of uniform. -/
theorem close_natCast {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℕ} {K : ℕ} (card : Fintype.card Ω = K)
    (onto : ∀ k < K, ∃ ω, f ω = k) (M : ℕ) [NeZero M] : Close (M / K) (law fun ω => (f ω : ZMod M)) (unif (ZMod M)) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (card ▸ Fintype.card_pos)
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  refine close_of_mass_le (by positivity) fun a _ => ?_
  have count : #(range (K / M)) ≤ #(univ.filter fun ω => (f ω : ZMod M) = a) :=
    card_le_card_of_surjOn (fun ω => f ω / M) fun q hq => by
      have : M * (q + 1) ≤ K := (Nat.mul_le_mul_left M (mem_range.1 hq)).trans (Nat.mul_div_le K M)
      obtain ⟨ω, hω⟩ := onto (a.val + M * q) (by linarith [a.val_lt])
      exact ⟨ω, by simp [hω], by simp only [hω, Nat.add_mul_div_left _ _ (NeZero.pos M), Nat.div_eq_of_lt a.val_lt, zero_add]⟩
  rw [mass_unif, Law.mass_def, pr_law, pr_unif, card, ZMod.card]
  generalize #(univ.filter fun ω => (f ω : ZMod M) = a) = c at count
  have : (K : ℝ) ≤ M * (c + 1) := by
    rw [card_range] at count
    exact_mod_cast (Nat.lt_mul_div_succ K (NeZero.pos M)).le.trans (Nat.mul_le_mul_left M (Nat.succ_le_succ count))
  rw [show (1 - M / K : ℝ) * (1 / M) = (K - M) / M / K by field_simp]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hM).2 (by linarith)) hK.le

/-! ## Bob's inputs -/

variable {n : ℕ} (z : Word n)

/-- The number in place `k` after the seed. The places hold the kind of coin, the level, the vertex, and then the stage, the round
and the point. -/
def field (k : Fin 6) (x : Input n) : ℕ := num (x ⟨k + 2, by omega⟩)

theorem field_seedInput (k : Fin 6) {l : List ℕ} {a : ℕ} (entry : l[k.val]? = some a) (fits : a < 2 ^ n ^ 2) :
    field k (seedInput z l) = a := by
  simp [field, seedInput, tuple, entry, num_bin fits]

/-- Inputs that differ in their last number give independent values. -/
theorem law_values {κ β : Type} [Finite κ] [Finite β] [Nonempty β] (l : List ℕ) (short : l.length ≤ 5) {index : κ → ℕ}
    (distinct : Function.Injective index) (fits : ∀ k, index k < 2 ^ n ^ 2) {φ : Output n → β} (balanced : law φ = unif β) :
    (law fun (H : Hash n) k => φ (H (seedInput z (l ++ [index k])))) = unif (κ → β) := by
  have : Function.Injective fun k => seedInput z (l ++ [index k]) := fun k k' same =>
    distinct (bin_injOn (fits k) (fits k') (by simpa using tuple_injective (by simp) (by simp; omega) same))
  exact (law_comp (law_restrict this) fun y k => φ (y k)).trans (law_pi_unif fun _ => balanced)

theorem law_word : (law fun y : Output n => y.2) = unif (Word n) := law_snd fun y => y

theorem shuffleCoins_congr {H H' : Hash n} {t v M r : ℕ}
    (same : ∀ kind k, kind = 1 ∨ kind = 2 → H (seedInput z [kind, t, v, M, r, k]) = H' (seedInput z [kind, t, v, M, r, k])) :
    shuffleCoins H z t v M r = shuffleCoins H' z t v M r := by
  simp only [shuffleCoins, same 1 _ (.inl rfl), same 2 _ (.inr rfl)]

/-- The coins of one round are nearly uniform. -/
theorem close_shuffleCoins (t v r : ℕ) {M : ℕ} [NeZero M] (two : 2 < 2 ^ n ^ 2) (fits : M ≤ 2 ^ n ^ 2) :
    Close (M / 4 ^ n ^ 2) (law fun H => shuffleCoins H z t v M r) (unif (Coins M)) := by
  have key := close_natCast (f := fun y : Fin 2 → Word n => num (y 0) + 2 ^ n ^ 2 * num (y 1)) (K := 2 ^ n ^ 2 * 2 ^ n ^ 2)
    (by simp [sq (2 ^ _)]) (fun k hk => ⟨![bin _ k, bin _ (k / 2 ^ n ^ 2)], by
      simp [num_bin (Nat.div_lt_of_lt_mul hk), num_bin_eq_mod, Nat.mod_add_div]⟩) M
  rw [← law_comp (law_values z [1, t, v, M, r] le_rfl Fin.val_injective (fun k : Fin 2 => k.2.trans two) law_word)] at key
  have bit : (law fun y : Output n => decide (y.1 0 = 1)) = unif Bool :=
    (law_fst fun y : Str (n + 1) => decide (y 0 = 1)).trans <|
      (law_comp (law_apply (K := fun _ : Fin (n + 1) => F2) 0) fun b => decide (b = 1)).trans (law_bijective (by decide))
  have bits := law_values z [2, t, v, M, r] le_rfl (ZMod.val_injective M) (fun x => x.val_lt.trans_le fits) bit
  have both := key.prod (.of_eq bits le_rfl)
  rw [unif_prod_unif, ← indep_of_dependsOn {x | field 0 x = 1}] at both
  · exact both.mono (by norm_num [← mul_pow])
  · exact fun H H' same => by simp only [fun k => same _ (field_seedInput z 0 (l := [1, t, v, M, r] ++ [k]) rfl (by omega))]
  · exact fun H H' same => funext fun x => by
      rw [same _ ((field_seedInput z 0 (l := [2, t, v, M, r] ++ [x.val]) rfl two).trans_ne (by decide))]

/-- **The coins of a shuffle are fresh.** -/
theorem freshCoins (t v : ℕ) {R B : ℕ} (two : 2 ≤ B) (hR : R ≤ 2 ^ n ^ 2) (hB : B < 2 ^ n ^ 2) :
    FreshCoins (law fun H => shuffleCoins H z t v) R B (B / 4 ^ n ^ 2) where
  uniform M _ hM r := (close_shuffleCoins z t v r (by omega) (by omega)).mono (by gcongr)
  rounds M r hr := indep_of_dependsOn {x | field 4 x ≠ r}
    (fun H H' same => stage_congr fun r' hr' => shuffleCoins_congr z fun _ _ _ =>
      same _ ((field_seedInput z 4 rfl (by omega)).trans_ne hr'.ne))
    fun H H' same => shuffleCoins_congr z fun _ _ _ => same _ (not_not.2 (field_seedInput z 4 rfl (by omega)))
  stages M hM pos := indep_of_dependsOn {x | field 3 x = M}
    (fun H H' same => stage_congr fun _ _ => shuffleCoins_congr z fun _ _ _ => same _ (field_seedInput z 3 rfl (by omega)))
    fun H H' same => shuffle_congr R fun K hK _ => shuffleCoins_congr z fun _ _ _ =>
      same _ ((field_seedInput z 3 (a := K) rfl (by omega)).trans_ne (by omega))

end SmallMemory.Seed
