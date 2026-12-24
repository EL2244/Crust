import BeyondAlekhnovich.Shortening.Shorten
import BeyondAlekhnovich.UniformFactor.Lemma
import BeyondAlekhnovich.Conventions.CosetRules

/-!
# A decomposition with few Kronecker products (Section 14)

The *excess* of a family is the exponent of the aspect ratio of its stacked matrix. The rewriting rule needs more
Kronecker products as the excess grows. Each round of shortening lowers the excess by one, so after a constant number of
rounds the rule is cheap, whatever the excess was.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared
set_option synthInstance.maxSize 2000

theorem Admissible.shortened {I J X R C κ ζ : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype R] [Fintype C]
    [Fintype κ] [Fintype ζ] {ε : ℝ} {E : Fam J (X × R) C} (h : Admissible ε E) (Z : ζ → Fam J (X × R) C) (ψ : ζ → F2) :
    Shortened 0 ε (fun c (_ : I) => Z c) (0 : κ → _) fun _ => combine Z ψ + E := by
  obtain ⟨M, F, narrow, thin, hE⟩ := h
  refine ⟨fun _ => .zero le_rfl, ψ, 0, fun s b => M s b.2, fun _ => F, narrow.reindex id Prod.snd rfl,
    thin.restrict Prod.snd id id rfl rfl, fun i j r c => ?_⟩
  simp [combine, hE, add_assoc]

/-- **Lemma 14.2, one round.** A family of large excess `f` can be `L ⋆ W` plus thin noise, where `W` is a fresh uniform
family of excess `f - 1`. -/
theorem one_round (hard : Assumption) (θ : ℕ) : ∀ᶠ f in atTop, ∀ d, ∃ x k, k + 1 = d + x ∧ ∀ᶠ p in atTop,
    ∀ m, d + x + p = m + f → ∀ (J : Index d) (R : Index p) (C : Index m),
      CosetCanLookUniform fun n S (F : Fam (J n) (Fin (n ^ x) × R n) (C n)) =>
        Thin (1 / (n : ℝ) ^ θ) F ∧ ∃ L : J n × Fin (n ^ x) → Fin (n ^ k) → F2, S = LinearMap.range (strips L) := by
  obtain ⟨w, z, g, hz, uniform⟩ := uniform_factor hard θ
  filter_upwards [(tendsto_sub_atTop_nat z).eventually (shortening hard w), eventually_ge_atTop z] with f short hf d
  obtain ⟨x, hx, short⟩ := short d
  refine ⟨z + x, d + (z + x) - 1, by omega, short.mono fun p short m excess J R C => ?_⟩
  -- A family is a double family whose first index has no digits.
  let i₀ (n : ℕ) : Fin (n ^ 0) := ⟨0, by simp⟩
  have only (n : ℕ) (i : Fin (n ^ 0)) : i = i₀ n := Fin.ext (Nat.lt_one_iff.1 i.2)
  have doubled : CanLookUniform fun n (π : (Fin n → Fin (n ^ 0) → Fam (J n) (Fin (n ^ x) × R n) (C n)) ×
      (Fin (n ^ 0) → Fam (J n) (Fin (n ^ x) × R n) (C n))) => Shortened 0 (1 / (n : ℝ) ^ w) π.1 π.2 := by
    refine (short m (by omega) J (.digits x) R C).map 1 (.of_forall fun n => ?_)
    refine ⟨fun Z => (fun c _ => Z c, 0), LinearMap.pi fun _ => .id, degLE_of_affine (by fun_prop),
      fun T => ⟨T (i₀ n), funext fun i => congrArg T (only n i).symm⟩, ?_⟩
    rintro Z _ ⟨ψ, E, admissible, rfl⟩
    exact admissible.shortened Z ψ
  refine (uniform (.digits 0) J (.digits x) R C (.digits 0) (.digits (z + x)) (.digits (d + (z + x) - 1)) (fun _ => 0)
    (fun _ => le_rfl) (by omega) rfl (by omega) doubled).map
    (.of_forall fun n => ⟨LinearMap.proj (i₀ n), fun T => ⟨fun _ => T, rfl⟩, ?_⟩)
  rintro S F ⟨thin, 𝒜, L, empty, mem⟩
  rw [empty.eq_bot, bot_sup_eq] at mem
  refine ⟨thin.restrict (Prod.mk (i₀ n)) id id rfl rfl, L, le_antisymm ?_ fun T hT => ⟨fun _ => T, (mem _).2 fun _ => hT, rfl⟩⟩
  rintro _ ⟨T, hT, rfl⟩
  exact (mem T).1 hT _

section
variable {M J K X X₁ Z Y N : Type} [Fintype M] [Fintype J] [Fintype X] [Fintype X₁] [Fintype Z] [Fintype Y] [Fintype N]

/-- The form (5.2): `T = Γ ⋆ U + F` with thin noise `F`. Every tile of every member is a secret combination of the
`U ν`. -/
def KroneckerSum (ε : ℝ) (U : Fam M N N) (T : Fam J (X × N) (Y × N)) : Prop := ∃ Γ F, Thin ε F ∧ T = kron Γ U + F

theorem KroneckerSum.mono {ε ε' : ℝ} {U : Fam M N N} {T : Fam J (X × N) (Y × N)} (h : KroneckerSum ε U T) (le : ε ≤ ε') :
    KroneckerSum ε' U T :=
  let ⟨Γ, F, thin, eq⟩ := h
  ⟨Γ, F, thin.mono le, eq⟩

/-- If `W` has the form, then so has `L ⋆ W + F`, because `⋆` is associative. -/
theorem KroneckerSum.strips_add [Fintype K] {ε ε' : ℝ} {U : Fam M N N} {W : Fam K (X₁ × N) (Y × N)} (h : KroneckerSum ε U W)
    (L : J × Z → K → F2) {F : Fam J (Z × X₁ × N) (Y × N)} (thin : Thin ε' F) (e : X ≃ Z × X₁) :
    KroneckerSum (ε + ε') U (restrict id (fun r : X × N => ((e r.1).1, (e r.1).2, r.2)) id (strips L W + F)) := by
  obtain ⟨Γ, F', thin', rfl⟩ := h
  refine ⟨fun j ν x y => ∑ k, L (j, (e x).1) k * Γ k ν (e x).2 y, _, ((thin'.strips L).add thin).restrict id
    (fun r : X × N => ((e r.1).1, (e r.1).2, r.2)) id (by simp [Fintype.card_congr e, mul_assoc]) rfl, ?_⟩
  funext j r c
  simp only [restrict_apply, Pi.add_apply, strips_apply, kron_apply, id, mul_add, Finset.sum_add_distrib, add_assoc,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

end

/-- All families of excess at most `f`, with large enough tiles, can be a sum of `n ^ μ` Kronecker products plus noise
of width `ε`. -/
def Decomposes (μ f : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ d, ∀ᶠ x in atTop, ∀ y m, d + x ≤ y + f → ∀ (J : Index d) (X : Index x) (Y : Index y) (N : Index m),
    CanLookUniform fun n (U : Fam (Fin (n ^ μ)) (N n) (N n)) (T : Fam (J n) (X n × N n) (Y n × N n)) => KroneckerSum (ε n) U T

theorem Decomposes.mono {μ f f' : ℕ} {ε ε' : ℕ → ℝ} (h : Decomposes μ f ε) (hf : f' ≤ f) (hε : ∀ᶠ n in atTop, ε n ≤ ε' n) :
    Decomposes μ f' ε' := fun d => (h d).mono fun _ h y m excess J X Y N =>
  (h y m (by omega) J X Y N).mono (hε.mono fun _ le _ _ h => h.mono le)

/-- At any one excess, the rewriting rule for the stacked matrix gives a decomposition. -/
theorem decomposes_of_rewriting (hard : Assumption) (θ f : ℕ) : ∃ μ, Decomposes μ f fun n => 1 / (n : ℝ) ^ θ := by
  obtain ⟨c, rule⟩ := rewriting hard
  refine ⟨c * (f + θ + 4 + 1), fun d => (eventually_ge_atTop (f + θ + 4)).mono fun x hx y m excess J X Y N => ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h, y = h + 4 + θ := ⟨y - 4 - θ, by omega⟩
  refine (rule (f + θ + 4) m h N N (J.prod X) Y (fun _ => Unit) (by omega) (by omega)).map 1 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨id, F2.linearMap (.mk' (fun T j r c => T () (r.2, j, r.1) (c.2, c.1)) fun _ _ => rfl), degLE_of_affine .id,
    fun T => ⟨fun _ r c => T r.2.1 (r.2.2, r.1) (c.2, c.1), rfl⟩, fun U T rewritten => ?_⟩
  obtain ⟨S, E, rank, hT⟩ := rewritten ()
  refine ⟨fun j ν x y => S ν (j, x) y, fun j r c => E (r.2, j, r.1) (c.2, c.1), .of_rows (by positivity)
    ((rank.transpose.submatrix Prod.swap fun p : J n × X n × N n => (p.2.2, p.1, p.2.1)).mono (le_of_eq ?_)), ?_⟩
  · simp only [Fintype.card_prod, Index.card]
    push_cast
    field_simp
    ring
  · funext j r c
    exact (hT _ _).trans (by simp [mul_comm])

/-- One round of shortening extends a decomposition to the next excess, with the same number of Kronecker products. -/
theorem decomposes_succ (hard : Assumption) (θ : ℕ) :
    ∀ᶠ f in atTop, ∀ μ ε, Decomposes μ f ε → Decomposes μ (f + 1) fun n => ε n + 1 / (n : ℝ) ^ θ := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (one_round hard θ)] with f round μ ε ih d
  obtain ⟨z, k, hk, round⟩ := round d
  obtain ⟨p₀, round⟩ := eventually_atTop.1 round
  filter_upwards [ih d, (tendsto_sub_atTop_nat z).eventually (ih k), eventually_ge_atTop (p₀ + z)]
    with x same shorter hx y m excess J X Y N
  by_cases small : d + x ≤ y + f
  · exact (same y m small J X Y N).mono (.of_forall fun n _ _ h => h.mono (le_add_of_nonneg_right (by positivity)))
  let e := X.equiv ((Index.digits z).prod (.digits (x - z))) (by omega)
  let rows (n : ℕ) (r : X n × N n) : Fin (n ^ z) × Fin (n ^ (x - z)) × N n := ((e n r.1).1, (e n r.1).2, r.2)
  have substituted : CanLookUniform fun n (U : Fam (Fin (n ^ μ)) (N n) (N n))
      (T : Fam (J n) (Fin (n ^ z) × Fin (n ^ (x - z)) × N n) (Y n × N n)) =>
      KroneckerSum (ε n + 1 / (n : ℝ) ^ θ) U (restrict id (rows n) id T) :=
    (round _ (by omega) _ (by omega) J ((Index.digits (x - z)).prod N) (Y.prod N)).subst
      (shorter y m (by omega) (.digits k) (.digits (x - z)) Y N)
      (.of_forall fun n S F ⟨thin, L, eq⟩ => ⟨strips L, eq, fun U W h => h.strips_add L thin (e n)⟩)
  refine substituted.map 1 (.of_forall fun n => ⟨id, restrict id (rows n) id, degLE_of_affine .id,
    restrict_surjective Function.injective_id (fun r r' h => ?_) Function.injective_id, fun _ _ h => h⟩)
  simp only [rows, Prod.mk.injEq] at h
  exact Prod.ext ((e n).injective (Prod.ext h.1 h.2.1)) h.2.2

/-- **Proposition 14.1.** The number of Kronecker products does not depend on the excess. -/
theorem kronecker (hard : Assumption) (θ : ℕ) : ∃ μ, ∀ f, Decomposes μ f fun n => 1 / (n : ℝ) ^ θ := by
  obtain ⟨f₀, step⟩ := eventually_atTop.1 (decomposes_succ hard (θ + 1))
  obtain ⟨μ, start⟩ := decomposes_of_rewriting hard (θ + 1) f₀
  have rounds (i : ℕ) : Decomposes μ (f₀ + i) fun n => ((i + 1 : ℕ) : ℝ) / n ^ (θ + 1) := by
    induction i with
    | zero => simpa using start
    | succ i ih => exact (step _ (by omega) _ _ ih).mono le_rfl (.of_forall fun n => le_of_eq (by push_cast; ring))
  exact ⟨μ, fun f => (rounds f).mono (by omega) (eventually_const_div_le _ _)⟩

end BeyondAlekhnovich
