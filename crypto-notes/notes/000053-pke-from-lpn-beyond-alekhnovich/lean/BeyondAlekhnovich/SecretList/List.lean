import BeyondAlekhnovich.SecretList.Pieces
import BeyondAlekhnovich.SecretList.Listed

/-!
# The secret list (Proposition 15.1)

Many uniform families look like independent random combinations of one secret list of thin families, plus thin noise
from one border. The widths in the list add up to `n ^ g`, where `g` depends neither on the number of families nor on
the number of their members. The proof is by induction on the excess.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared
set_option synthInstance.maxSize 2000

private theorem inv_pow_le {n a b : ℕ} (hn : 0 < n) (h : a ≤ b) : 1 / (n : ℝ) ^ b ≤ 1 / (n : ℝ) ^ a :=
  one_div_pow_le_one_div_pow_of_le (Nat.one_le_cast.2 hn) h

private theorem pow_mul_inv_pow {n a b c : ℕ} (hn : 0 < n) (h : a = c + b) : (n : ℝ) ^ a * (1 / (n : ℝ) ^ b) = (n : ℝ) ^ c := by
  rw [h, pow_add]
  field_simp

/-- There are lists with the given bounds for all double families of excess `f` whose members are large enough. -/
def ListsAt (f : ℕ) (ρ total ε : ℕ → ℝ) : Prop :=
  ∀ h d, ∀ᶠ p in atTop, ∀ m, d + p = m + f →
    ∀ (I : Index h) (J : Index d) (R : Index p) (C : Index m), HasList I J R C ρ total ε

theorem ListsAt.mono {f : ℕ} {ρ total ε total' ε' : ℕ → ℝ} (lists : ListsAt f ρ total ε)
    (le : ∀ᶠ n in atTop, total n ≤ total' n ∧ ε n ≤ ε' n) : ListsAt f ρ total' ε' := fun h d =>
  (lists h d).mono fun _ list m excess I J R C => (list m excess I J R C).mono rfl rfl (le.mono fun _ le => ⟨le_rfl, le⟩)

/-- One Kronecker decomposition gives a list whose total width grows with the excess. -/
theorem lists_of_small_excess (hard : Assumption) (θ : ℕ) :
    ∃ g, ∀ f, ListsAt f (fun n => 1 / (n : ℝ) ^ θ) (fun n => (n : ℝ) ^ (g + f)) fun n => 1 / (n : ℝ) ^ θ := by
  obtain ⟨μ, decompose⟩ := kronecker hard θ
  obtain ⟨c, product⟩ := matrix_product
  refine ⟨μ + c, fun f h d => ?_⟩
  obtain ⟨x, decompose, hx⟩ := ((decompose (h + f) (h + d)).and (eventually_ge_atTop f)).exists
  filter_upwards [(tendsto_sub_atTop_nat x).eventually (product (d + x)), eventually_ge_atTop (x + θ)]
    with p product hp m excess I J R C
  obtain ⟨y, hy⟩ : ∃ y, d + x = y + f := ⟨d + x - f, by omega⟩
  generalize hs : p - x = s at product
  obtain ⟨P, hP⟩ := (Filter.skolem (P := fun n lr => ∃ P : FastProduct (J n × Fin (n ^ x)) (Fin (n ^ y)) (Fin (n ^ s))
      (Fin (n ^ (d + x + s + c))), lr = (P.left, P.right))).1 (by
    filter_upwards [product, eventually_gt_atTop 0] with n product hn
    obtain ⟨P⟩ := (product (J n × Fin (n ^ x)) (Fin (n ^ y)) (Fin (n ^ s)) (by simp [pow_add])
      (by simpa using Nat.pow_le_pow_right hn (show y ≤ d + x by omega)) (by simp)).fastProduct
    exact ⟨_, P, rfl⟩)
  have curried : CanLookUniform fun n (U : Fam (Fin (n ^ μ)) (Fin (n ^ s)) (Fin (n ^ s)))
      (T : I n → Fam (J n) (Fin (n ^ x) × Fin (n ^ s)) (Fin (n ^ y) × Fin (n ^ s))) =>
      KroneckerSum (1 / (n : ℝ) ^ θ) U (Function.uncurry T) :=
    (decompose y s (by omega) (I.prod J) (.digits x) (.digits y) (.digits s)).map 1 (.of_forall fun n =>
      ⟨id, F2.linearMap (.mk' Function.curry fun _ _ => rfl), degLE_of_affine .id, fun T => ⟨Function.uncurry T, rfl⟩,
        fun _ _ h => h⟩)
  have list : HasList I J ((Index.digits x).prod (.digits s)) ((Index.digits y).prod (.digits s))
      (fun n => 1 / (n : ℝ) ^ (y + s)) (fun n => (n : ℝ) ^ (μ + c + f)) fun n => 1 / (n : ℝ) ^ θ := by
    refine curried.to_coset (d := 1)
      (fun n U => (Fintype.linearCombination F2 (stackedPieces (P n).1 (P n).2 U)).compLeft (I n))
      (fun n H => degLE_combinations (degLE_stackedPieces (P n).1 (P n).2) H) ?_
    filter_upwards [hP, eventually_gt_atTop 0] with n ⟨Q, hQ⟩ hn U T ⟨Γ, F, thin, hT⟩
    rw [hQ]
    refine ⟨fun i k => Q.coeff (fun s => Γ (i, s.1) k.1 s.2) k.2, Function.curry F, funext fun i => ?_, thin, _,
      (ThinlySpanned.of_list (ρ := 1 / (n : ℝ) ^ (y + s)) (by positivity)
        (thin_stackedPieces Q.left Q.right U (by positivity) ?_)).mono le_rfl ?_, ?_⟩
    · exact (funext fun j => congrFun hT (i, j)).trans
        (congrArg (· + Function.curry F i) (kron_eq_combine Q (fun j => Γ (i, j)) U))
    · simp [← pow_add, hn.ne']
    · simpa [← pow_add] using (pow_mul_inv_pow hn (show μ + (d + x + s + c) = μ + c + f + (y + s) by omega)).le
    · exact range_combinations _
  exact list.mono (by omega) (by omega) ((eventually_gt_atTop 0).mono fun n hn => ⟨inv_pow_le hn (by omega), le_rfl, le_rfl⟩)

/-- Steps 1 and 2. Two Kronecker decompositions leave a combination of a public list of families of rank one, a
shortened family, and thin noise. The list has only `n ^ g` entries for each row, whatever the excess is. -/
theorem two_decompositions (hard : Assumption) (w : ℕ) : ∃ g, ∀ f h d, ∃ x ≥ w, ∀ᶠ s in atTop, ∀ (I : Index h) (J : Index d),
    ∃ (m c : ℕ) (C : Index m) (κ : Index c), d + x + s = m + f ∧ c = g + (x + s) ∧
      CanLookUniform fun n (π : (Fin n → I n → Fam (J n) (Fin (n ^ x) × Fin (n ^ s)) (C n)) ×
        (κ n → Fam (J n) (Fin (n ^ x) × Fin (n ^ s)) (C n))) =>
          Shortened (1 / (n : ℝ) ^ (x + s)) (1 / (n : ℝ) ^ w) π.1 π.2 := by
  obtain ⟨μ, decompose⟩ := kronecker hard (w + 1)
  obtain ⟨c, product⟩ := matrix_product
  refine ⟨2 * μ + c, fun f h d => ?_⟩
  obtain ⟨y, first, second, hy⟩ := (((tendsto_add_atTop_nat f).eventually (decompose (h + f) (h + d))).and
    ((decompose (h + μ) (h + μ)).and (eventually_ge_atTop w))).exists
  generalize hx : y + f = x at first
  refine ⟨x, by omega, (product x).mono fun s product I J => ⟨_, _, ((Index.digits y).prod J).prod (.digits s),
    (Index.digits μ).prod ((Index.digits μ).prod (.digits (x + s + c))), by omega, by omega, ?_⟩⟩
  have both : CanLookUniform fun n (π : Fam (Fin (n ^ μ)) (Fin (n ^ s)) (Fin (n ^ s)) × Fam (Fin (n ^ μ)) (J n) (J n))
      (T : Fam (I n × J n) (Fin (n ^ x) × Fin (n ^ s)) ((Fin (n ^ y) × J n) × Fin (n ^ s))) =>
      ∃ W F, KroneckerSum (1 / (n : ℝ) ^ (w + 1)) π.2 W ∧ Thin (1 / (n : ℝ) ^ (w + 1)) F ∧ T = firstTerm π.1 W + F :=
    (first _ s (by omega) (I.prod J) (.digits x) ((Index.digits y).prod J) (.digits s)).subst
      (second x d (by omega) (I.prod (.digits μ)) (.digits y) (.digits x) J) (d := 1) (fun _ => firstTerm)
      (fun _ W => degLE_firstTerm W)
      (.of_forall fun n U T ⟨Γ, F, thin, hT⟩ =>
        ⟨fun k y r => Γ (k.1, r.2) k.2 r.1 y, F, hT, fun U' W hW => ⟨W, F, hW, thin, rfl⟩⟩)
  refine both.map 2 ?_
  filter_upwards [product, eventually_const_div_le 2 w, eventually_gt_atTop 0] with n product twice hn
  obtain ⟨P⟩ := (product (Fin (n ^ x)) (Fin (n ^ y)) (Fin (n ^ s)) (by simp)
    (by simpa using Nat.pow_le_pow_right hn (show y ≤ x by omega)) (by simp)).fastProduct
  refine ⟨fun π => (0, doublePieces P.left P.right π.1 π.2), F2.linearMap (.mk' Function.curry fun _ _ => rfl),
    degLE_pair (.const _) (degLE_doublePieces P.left P.right), fun T => ⟨Function.uncurry T, rfl⟩, ?_⟩
  rintro π _ ⟨W, F, hW, thin, rfl⟩
  exact shortened_of_two_decompositions P π.1 (by positivity) (by simp [← pow_add, hn.ne']) (by positivity)
    (le_trans (le_of_eq (by ring)) twice) hW thin

/-- Step 3. Make the shortened family uniform, and substitute a list of the next smaller excess for it. -/
theorem lists_succ (hard : Assumption) (θ : ℕ) : ∃ g : ℕ, ∀ᶠ f in atTop, ∀ total ε,
    ListsAt f (fun n => 1 / (n : ℝ) ^ θ) total ε →
    ListsAt (f + 1) (fun n => 1 / (n : ℝ) ^ θ) (fun n => (n : ℝ) ^ g + total n) fun n => 1 / (n : ℝ) ^ θ + ε n := by
  obtain ⟨w, z, g₁, hz, uniform⟩ := uniform_factor hard θ
  obtain ⟨g₂, two⟩ := two_decompositions hard w
  refine ⟨g₁ + g₂, (eventually_ge_atTop z).mono fun f hf total ε ih h d => ?_⟩
  obtain ⟨x, hx, two⟩ := two (f + 1 - z) h d
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = d + (z + x) := ⟨d + (z + x) - 1, by omega⟩
  filter_upwards [(tendsto_sub_atTop_nat (z + x)).eventually (two.and (ih h k)), eventually_ge_atTop (z + x + θ)]
    with p both hp m excess I J R C
  generalize hs : p - (z + x) = s at both
  obtain ⟨m', c, C', κ, hm, hc, shortened⟩ := both.1 I J
  suffices list : HasList I J ((Index.digits (z + x)).prod (.digits s)) C' (fun n => 1 / (n : ℝ) ^ θ)
      (fun n => (n : ℝ) ^ (g₁ + g₂) + total n) fun n => 1 / (n : ℝ) ^ θ + ε n from
    list.mono (by omega) (by omega) (.of_forall fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
  refine (uniform I J (.digits x) (.digits s) C' κ (.digits (z + x)) (.digits k) _ (fun _ => by positivity) (by omega) rfl hk
    shortened).subst_coset (both.2 m' (by omega) I (.digits k) (.digits s) C') ?_
  filter_upwards [eventually_gt_atTop 0] with n hn S F ⟨thin, 𝒜, L, spanned, mem⟩
  refine ⟨(strips L).compLeft (I n), tuplesIn (I n) 𝒜, ?_, ?_⟩
  · rw [← tuplesIn_range, ← tuplesIn_sup]
    exact Submodule.ext fun T => (mem T).trans mem_tuplesIn.symm
  · rintro _ F' ⟨thin', 𝒜', spanned', rfl⟩
    refine ⟨thin.add (thin'.strips_each L), _, (spanned.mono (inv_pow_le hn (by omega)) (pow_mul_inv_pow hn (by omega)).le).sup
      (spanned'.map (strips L) fun _ _ _ h => h.strips L), ?_⟩
    rw [tuplesIn_sup, tuplesIn_map]

/-- **Proposition 15.1.** One bound `n ^ g` on the total width of the list serves for every excess. -/
theorem secret_list (hard : Assumption) (θ : ℕ) :
    ∃ g : ℕ, ∀ f, ListsAt f (fun n => 1 / (n : ℝ) ^ θ) (fun n => (n : ℝ) ^ g) fun n => 1 / (n : ℝ) ^ θ := by
  obtain ⟨g₁, start⟩ := lists_of_small_excess hard (θ + 1)
  obtain ⟨g₂, step⟩ := lists_succ hard (θ + 1)
  obtain ⟨f₀, step⟩ := eventually_atTop.1 step
  let g := g₁ + f₀ + g₂
  have pow_le {a : ℕ} (h : a ≤ g) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ (n : ℝ) ^ g :=
    (eventually_gt_atTop 0).mono fun n hn => pow_le_pow_right₀ (by exact_mod_cast hn) h
  -- The constants grow with the excess, but the exponents do not.
  have rounds (f : ℕ) : ∃ c : ℕ,
      ListsAt f (fun n => 1 / (n : ℝ) ^ (θ + 1)) (fun n => c * (n : ℝ) ^ g) fun n => c / (n : ℝ) ^ (θ + 1) := by
    have small {f : ℕ} (hf : f ≤ f₀) : ListsAt f (fun n => 1 / (n : ℝ) ^ (θ + 1)) (fun n => (1 : ℕ) * (n : ℝ) ^ g)
        fun n => (1 : ℕ) / (n : ℝ) ^ (θ + 1) :=
      (start f).mono ((pow_le (a := g₁ + f) (by omega)).mono fun n le => by simpa using le)
    induction f with
    | zero => exact ⟨1, small (Nat.zero_le _)⟩
    | succ f ih =>
      by_cases hf : f + 1 ≤ f₀
      · exact ⟨1, small hf⟩
      obtain ⟨c, ih⟩ := ih
      exact ⟨c + 1, (step f (by omega) _ _ ih).mono ((pow_le (a := g₂) (by omega)).mono fun n le =>
        ⟨by push_cast; linarith, le_of_eq (by push_cast; ring)⟩)⟩
  refine ⟨g + 1, fun f h d => ?_⟩
  obtain ⟨c, lists⟩ := rounds f
  refine (lists h d).mono fun p list m excess I J R C => (list m excess I J R C).mono rfl rfl ?_
  filter_upwards [eventually_const_div_le c θ, eventually_ge_atTop c, eventually_gt_atTop 0] with n small hc hn
  exact ⟨inv_pow_le hn (by omega), by rw [pow_succ' _ g]; gcongr, small⟩

end BeyondAlekhnovich
