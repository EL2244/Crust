import CipherToDecoding.Rates.LowRank
import CipherToDecoding.Rates.LowRankNoise
import CipherToDecoding.Rates.Regular

/-!
# Many syndromes with a common support

Lemma 14.6. Let `Z` be uniform on a secret set of rows and zero elsewhere. Then `H Z` is pseudorandom, even if `H` has
more rows than the secret set has elements. The point is that the ratio of length to support that this needs depends
only on the surplus of rows, and not on the size of the problem.

Our supports are regular, with one uniform place in each of the *live* blocks. The paper's are uniform sets.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix Packing
open Fintype (card)

/-- The places `p q` of the live blocks `q`. -/
def Used {Q B : Type} (live : Finset Q) (p : Q → B) (i : Q × B) : Prop := i.1 ∈ live ∧ i.2 = p i.1

/-- With `λ ^ (c + K)` live blocks of length `λ ^ (q x + K)`, the `λ ^ (c + x)` checks of `λ ^ c` secrets look
uniform. -/
def CommonSupport (q K : ℕ) : Prop :=
  ∀ (c x : ℕ) (R J Q : ℕ → Type) [∀ s, Fintype (R s)] [∀ s, Fintype (J s)] [∀ s, Fintype (Q s)] [Few R] [Few J] [Few Q]
    (live : ∀ s, Finset (Q s)), (UpTo (c + x) fun s => card (R s)) → (UpTo c fun s => card (J s)) →
    (∀ᶠ s in atTop, 2 ^ ((c + K) * s) ≤ (live s).card) →
    Hidden fun s => (unif (Q s → Fin (2 ^ ((q * x + K) * s)))).bind fun p =>
      (unif (Matrix (Q s × Fin (2 ^ ((q * x + K) * s))) (J s) F2)).bind fun Z =>
      law fun H : Matrix (R s) (Q s × Fin (2 ^ ((q * x + K) * s))) F2 => (H, H * (keep (Used (live s) p) * Z))

section Spread
variable {Q B L A Y J : Type} [Fintype Q] [Fintype B] [Fintype L] [Fintype A] [Fintype Y] [AddCommGroup B]
  (live : Finset Q) (source : Q → L) (place : A → B) (g : Matrix Q Y F2) (shift : Q → B)

open Classical in
/-- Each live block `q` copies the block `source q` of the old secrets, shifted by `shift q`. Its row is the combination
`g q` of the old rows `Y`. -/
def spread : Matrix (Q × B) (Y × L × A) F2 :=
  of fun i c => if c.2.1 = source i.1 ∧ i.1 ∈ live ∧ i.2 = shift i.1 + place c.2.2 then g i.1 c.1 else 0

omit [Fintype Q] [Fintype B] in
/-- The old secrets can be read back if, for each old block, the rows `g q` of its copies span everything. -/
theorem spread_injective {M : Type} (copy : L × M → Q) (copies : ∀ c, copy c ∈ live ∧ source (copy c) = c.1)
    (apart : Injective place) (independent : ∀ l, Injective (g.submatrix (fun m => copy (l, m)) id).mulVec) :
    Injective (spread live source place g shift).mulVec := by
  have read (v : Y × L × A → F2) (l m a) :
      (spread live source place g shift *ᵥ v) (copy (l, m), shift (copy (l, m)) + place a) =
        (g.submatrix (fun m => copy (l, m)) id *ᵥ fun y => v (y, l, a)) m := by
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun y _ => (Fintype.sum_eq_single (l, a) ?_).trans ?_)
    · refine fun c ne => mul_eq_zero_of_left (ite_eq_right fun h => ne (Prod.ext ?_ ?_)) _
      exacts [h.1.trans (copies _).2, (apart (add_left_cancel h.2.2)).symm]
    · exact congrArg (· * v (y, l, a)) (ite_eq_left ⟨(copies (l, m)).2.symm, (copies _).1, rfl⟩)
  exact fun v v' same => funext fun ⟨y, l, a⟩ => congrFun (@independent l (fun y => v (y, l, a)) (fun y => v' (y, l, a))
    (funext fun m => (read v l m a).symm.trans ((congrFun same _).trans (read v' l m a)))) y

/-- For a regular `e`, each live block of the new secrets has one row of `g X`, and zeros elsewhere. -/
theorem spread_mul_tensor (X : Matrix Y J F2) {e : L × A → F2} {a : L → A} (one : ∀ l, e (l, a l) = 1)
    (rest : ∀ l, ∀ b ≠ a l, e (l, b) = 0) : spread live source place g shift * tensor X e =
      keep (Used live (shift + fun q => place (a (source q)))) * (g * X).submatrix Prod.fst id := by
  classical
  ext i j
  have term (y) : ∑ c, spread live source place g shift i (y, c) * tensor X e (y, c) j =
      if Used live (shift + fun q => place (a (source q))) i then g i.1 y * X y j else 0 := by
    refine (Fintype.sum_eq_single (source i.1, a (source i.1)) ?_).trans ?_
    · rintro ⟨l, b⟩ ne
      by_cases same : l = source i.1
      · simp [tensor, rest l b fun h => ne (by rw [h, same])]
      · simp [spread, same]
    · simp only [spread, tensor, of_apply, one, mul_one, true_and, ite_mul, zero_mul]
      exact if_congr Iff.rfl rfl rfl
  rw [keep_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [term]
  split_ifs
  exacts [rfl, Finset.sum_const_zero]

/-- Only one row of each block matters. -/
theorem ex_keep_used [Fintype J] (p : Q → B) (φ : Matrix (Q × B) J F2 → ℝ) :
    ((unif _).ex fun Z : Matrix (Q × B) J F2 => φ (keep (Used live p) * Z)) =
      (unif _).ex fun Z : Matrix Q J F2 => φ (keep (Used live p) * Z.submatrix Prod.fst id) := by
  classical
  rw [← law_rows (J := J) (f := fun q => (q, p q)) fun _ _ h => congrArg Prod.fst h, ex_law]
  refine Law.ex_congr _ fun Z => congrArg φ (Matrix.ext fun i j => ?_)
  rw [keep_mul, keep_mul]
  exact ite_congr rfl (fun used => congrArg (Z · j) (Prod.ext rfl used.2)) fun _ => rfl

end Spread

variable {Q B L A Y J M R : ℕ → Type} [∀ s, Fintype (Q s)] [∀ s, Fintype (B s)] [∀ s, Fintype (L s)]
  [∀ s, Fintype (A s)] [∀ s, Fintype (Y s)] [∀ s, Fintype (J s)] [∀ s, Fintype (M s)] [∀ s, Fintype (R s)]
  [∀ s, AddCommGroup (B s)] [Few Q] [Few B] [hL : Few L] [Few A] [Few Y] [Few R]

/-- Step 3 of Lemma 14.6. If each old block is copied `M` times, a random `spread` is injective, and it takes `X ⊗ e` to
uniform rows at uniform places. -/
theorem hidden_spread {π : ∀ s, Law (Matrix (Y s) (J s) F2 × (L s × A s → F2))}
    (h : Hidden fun s => (π s).bind fun p => law fun H : Matrix (R s) (Y s × L s × A s) F2 => (H, H * tensor p.1 p.2))
    (good : ∀ᶠ s in atTop, ∀ p ∈ (π s).support, Injective p.1.mulVec ∧ Regular p.2) {live : ∀ s, Finset (Q s)}
    (many : ∀ᶠ s in atTop, card (L s × M s) ≤ (live s).card) (room : Negl fun s => 2 ^ card (Y s) / 2 ^ card (M s))
    (long : ∀ᶠ s in atTop, card (A s) ≤ card (B s)) :
    Hidden fun s => (unif (Q s → B s)).bind fun p => (unif (Matrix (Q s × B s) (J s) F2)).bind fun Z =>
      law fun H : Matrix (R s) (Q s × B s) F2 => (H, H * (keep (Used (live s) p) * Z)) := by
  obtain ⟨place, apart⟩ := exists_injective long
  have assign (s) : ∃ source : Q s → L s, card (L s × M s) ≤ (live s).card →
      ∃ copy : L s × M s ↪ Q s, ∀ c, copy c ∈ live s ∧ source (copy c) = c.1 := by
    by_cases le : card (L s × M s) ≤ (live s).card
    · obtain ⟨copy, inside⟩ := Embedding.exists_of_card_le_finset le
      exact ⟨extend copy Prod.fst fun _ => (hL.nonempty s).some,
        fun _ => ⟨copy, fun c => ⟨inside ⟨c, rfl⟩, copy.injective.extend_apply _ _ c⟩⟩⟩
    · exact ⟨fun _ => (hL.nonempty s).some, fun h => (le h).elim⟩
  choose source copies using assign
  have rare : Negl fun s => (unif (Matrix (Q s) (Y s) F2)).pr fun g =>
      ¬∀ shift, Injective (spread (live s) (source s) (place s) g shift).mulVec := by
    refine (room.feasible_mul (Few.card L)).of_le ?_
    filter_upwards [many, apart] with s many apart
    obtain ⟨copy, copies⟩ := copies s many
    refine le_trans (Law.pr_mono _ fun g bad => not_forall.1 fun independent => bad fun shift => ?_)
      (Law.pr_exists_le_card_mul_const _ fun l =>
        pr_dependent_on_rows (f := fun m => copy (l, m)) fun _ _ h => congrArg Prod.snd (copy.injective h))
    exact spread_injective _ _ _ g shift copy copies apart independent
  have moved : Hidden fun s => (unif (Matrix (Q s) (Y s) F2)).bind fun g => (unif (Q s → B s)).bind fun shift =>
      (π s).bind fun p => law fun H : Matrix (R s) (Q s × B s) F2 =>
        (H, H * (spread (live s) (source s) (place s) g shift * tensor p.1 p.2)) := by
    refine .bind_of_good _ _ rare fun g _ inj => .bind _ fun shift _ => ?_
    simpa only [add_zero] using hidden_transport (X := fun _ p => tensor p.1 p.2) (N := fun _ _ => 0) (ρ := π) (Q := R)
      (by simpa only [add_zero] using h) _ (inj.mono fun s inj => inj (shift s))
  -- the shifts make the places uniform, and `g` makes the rows uniform
  refine moved.of_alike (.of_eventually_eq (good.mono fun s good => ?_))
  same_law φ
  simp only [Law.ex_comm _ (π s)]
  refine (Law.ex_const (π s) _).symm.trans (Law.ex_congr_support _ fun p hp => ?_)
  choose a one rest using (good p hp).2
  simp only [spread_mul_tensor _ _ _ _ _ p.1 one rest]
  refine (ex_shift (fun q => place s (a (source s q))) _).trans ?_
  draw shift from unif (Q s → B s)
  exact (ex_keep_used _ _ fun Z => (unif _).ex fun H : Matrix (R s) (Q s × B s) F2 => φ (H, H * Z)).trans
    (ex_unif_comp (law_mul_of_injective (good p hp).1) _).symm

/-- **Lemma 14.6,** from decoding with few checks and LPN at one polynomial rate. -/
theorem exists_commonSupport (few : FewChecks) {d : ℕ} (pos : 0 < d)
    (lpn : DecisionLPN Polynomially fun k => (k : ℝ) ^ (-(1 / d : ℝ))) : ∃ q > 0, ∃ K, CommonSupport q K := by
  obtain ⟨a, exact⟩ := exists_exact few
  refine ⟨a * d + 1, by omega, a * (19 * d + 6) + 12, fun c x R J Q _ _ _ _ _ _ live checks secrets many => ?_⟩
  obtain ⟨S, length, weight, exact⟩ := exact (d * (x + 10 + 9) + 3 + 2)
  -- matrices of `λ ^ c × λ ^ c` cells of shape `λ ^ (x + 10) × λ ^ 9`, with an error of rank `λ ^ (c + 7)`
  obtain ⟨μ, low, hard⟩ := (exact.regular weight).lowRank_noise S.weight_regular lpn pos (by omega) c
    (fun s => Fin (2 ^ ((x + 10) * s))) (fun s => Fin (2 ^ (9 * s)))
    (by simp only [Fintype.card_prod]; exact (UpTo.fin _).mul (.fin _))
  have side {b n : ℕ} (h : n = c + b) (s : ℕ) : 2 ^ (n * s) ≤ card (Digits (2 ^ s) c × Fin (2 ^ (b * s))) := by
    rw [h, add_mul, pow_add, pow_mul' 2 c]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, le_rfl]
  -- removing the error leaves an exact system with many secrets, which we spread over the live blocks
  obtain ⟨Y, _, _, π, size, good, hidden⟩ := remove_lowRank (R := R) (J := J) (r := c + x + 8) hard low secrets.weaken
    checks.weaken (by omega) (side (by omega)) (side (by omega))
  refine hidden_spread (M := fun s => Fin (2 ^ ((c + 9) * s))) hidden good ?_ size.negl ?_
  · simp only [Fintype.card_prod]
    filter_upwards [many, ((UpTo.fin 3).mul (.fin (c + 9))).weaken (b := c + (a * (19 * d + 6) + 12))]
      with s many few using few.trans many
  · simp only [Fintype.card_option, Fintype.card_fin]
    refine (length.add (.of_small (.const 1))).weaken ?_
    rw [show a * (d * (x + 10 + 9) + 3 + 2 + 1) = a * d * x + a * (19 * d + 6) by ring, add_mul (a * d)]
    omega

end CipherToDecoding.Rates
