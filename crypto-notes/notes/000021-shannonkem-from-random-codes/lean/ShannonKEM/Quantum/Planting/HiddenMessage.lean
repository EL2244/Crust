import ShannonKEM.Quantum.Planting.OneMessage
import ShannonKEM.Quantum.Reprogramming.Halting
/-!
# In the planted game the message has to be guessed

The detached game does not depend on the message or the pre-key of the challenge. So a query with its
salt has the right point with probability 2^-m, and no other query has. The planted game is therefore
close to the detached one, in proportion to the load of the queries with this salt.
-/
set_option exponentiation.threshold 2000
noncomputable section
namespace ShannonKEM.KEM.Planting
open Classical Sum Function Params Chain Reprogramming
variable {L : QuantumLevel} {S m : ℕ} {r : Resources} (X : L.params.Implementation) (n : Fin S)
  (φ : FlagRule m) (real : Bool) (seed ζ : Seed) (xs : Fin S → L.params.Point)

variable (L) in
/-- Where the salt lies in a query. -/
def saltPosition : ∀ k, Fin 256 → L.queries.Query k
  | .hash, i => inr (inl i)
  | .decaps, i => inl i

/-- The mean weight of a query, for a uniform message and pre-key. -/
def guessWeight (salt : Bits (Fin 256)) : L.queries.Weight := fun k q =>
  unitWeight L.params.κ / 2 ^ L.params.m *
    (saltWeight salt (saltPosition L) k q + 1 / 2 ^ 26 * L.queries.cost k)

theorem guessWeight_nonneg (salt k q) : 0 ≤ guessWeight (L := L) salt k q :=
  mul_nonneg (div_nonneg (unitWeight_nonneg _) (by positivity))
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (oneIf_nonneg _)) (by positivity))

theorem pr_point {P : Params} (x : P.Point) (salt : Bits (Fin 256)) :
    (unif (Bits (Fin P.m))).pr (fun μ => x = (salt ⧺ μ)) ≤ 1 / 2 ^ P.m * oneIf (x ∘ inl = salt) :=
  pr_le_oneIf_mul (fun _ h => congrArg (· ∘ inl) h)
    (pr_bits_le fun _ _ a b => congrArg (· ∘ inr) (a.symm.trans b))

theorem le_guessWeight (hL : L.IsSpecified) (salt k q) :
    (unif (Bits (Fin L.params.m))).ex (fun μ => pointWeight (salt ⧺ μ) k q + 2 ^ 17 * (1 / 2 ^ 320)) ≤
      guessWeight salt k q := by
  have size := sizes hL
  have := size.chain
  have length := le_inv_length size.short
  have cost := le_unitWeight_mul hL k
  have message : (1 : ℝ) / 2 ^ 264 ≤ 1 / 2 ^ L.params.m :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) size.m_le)
  have floor := mul_le_mul message (show 1 / 2 ^ 12 ≤ unitWeight L.params.κ * L.queries.cost k by
    linarith) (by positivity) (by positivity)
  have some := mul_nonneg (le_trans (by positivity) message) (oneIf_nonneg (q ∘ saltPosition L k = salt))
  have point : (unif (Bits (Fin L.params.m))).ex (fun μ => pointWeight (salt ⧺ μ) k q) ≤
      2001 / 1000 * (1 / L.params.κ) * (1 / 2 ^ L.params.m * oneIf (q ∘ saltPosition L k = salt)) +
        2 / 2 ^ 544 := by
    cases k
    · exact (Law.ex_const_mul ..).trans_le (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (pr_point (pointOf (P := L.params) q) salt) (by positivity)) (by positivity))
    · exact (Law.ex_const ..).trans_le (le_add_of_nonneg_left (mul_nonneg (by positivity) some))
  rw [Law.ex_add, Law.ex_const, guessWeight, saltWeight, div_eq_mul_one_div (unitWeight _)]
  generalize (1 : ℝ) / 2 ^ L.params.m = p at *
  linarith [mul_le_mul_of_nonneg_right cost some]

/-- A real key is a uniform string that is then written into the final hash function. -/
theorem exists_rekeying (size : Sizes L.params) (pk K ct) :
    ∃ write : L.params.Hash → (Fin S → Bits (Fin L.params.keyLength)) → L.params.Hash,
      (∀ final random q, seedOf q ≠ K → write final random q = final q) ∧
      (∀ final random, real = true → X.derive (write final random) pk K ct = random n) ∧
      ∀ Φ : _ → _ → ℝ, (real = true → ∀ final random, Φ final random = Φ final 0) →
        (unif _).ex (fun final => (unif _).ex (Φ final)) =
          (unif _).ex fun final => (unif _).ex fun random => Φ (write final random) random := by
  cases real
  · exact ⟨fun final _ => final, fun _ _ _ _ => rfl, fun _ _ => nofun, fun _ _ => rfl⟩
  obtain ⟨a, ha, derive⟩ : ∃ a : Bits L.params.HashInput, seedOf a = K ∧
      ∀ final, X.derive final pk K ct = slice (bitAt (final a)) 0 := by
    simp only [Implementation.derive]
    exact ⟨hashInput 20 _ K _ _, seedOf_hashInput, fun _ => rfl⟩
  let e (i : Fin L.params.keyLength) : Fin 1088 := ⟨0 + i, by have := size.key; omega⟩
  have inj : Injective e := fun _ _ h => Fin.ext (by simpa [e] using h)
  have block := isPart_extend (B := Bit) inj
  have part : IsPart (fun (final : L.params.Hash) i => final a (e i))
      fun final key => update final a (extend e key (final a)) :=
    ⟨fun _ _ => by simp only [update_self, inj.extend_apply],
      fun _ => by simp only [block.set_get, update_eq_self],
      fun _ _ _ => by simp only [update_self, block.set_set, update_idem]⟩
  refine ⟨fun final random => update final a (extend e (random n) (final a)),
    fun _ _ q h => update_of_ne (fun eq => h (by rw [eq, ha])) .., fun final random _ => ?_, fun Φ h => ?_⟩
  · simp only [derive, update_self]
    exact funext fun i => (bitAt_val _ (e i)).trans (inj.extend_apply ..)
  · obtain ⟨Ψ, rfl⟩ : ∃ Ψ : _ → ℝ, Φ = fun final _ => Ψ final := ⟨_, funext fun _ => funext (h rfl _)⟩
    simp only [Law.ex_const]
    rw [Law.ex_comm]
    exact (ex_redraw part _).trans (ex_unif_comp (law_apply (K := fun _ => Bits _) n) _).symm

/-! ## The games as distributions of what a program is given -/

def views (st : L.params.Stage S) : Law (View (L.queries.flagged m) (L.params.Challenge S)) :=
  (unif L.params.Hash).bind fun final => (unif _).map fun random =>
    (flaggedBy X n φ st final, st.inputWith X final real random)

/-- Draw the message of challenge `n` again. -/
def newMessage : Law (Fin S → L.params.Point) := (unif _).map fun μ => update xs n (xs n ∘ inl ⧺ μ)

def plantedViews : Law (View (L.queries.flagged m) (L.params.Challenge S)) :=
  (unif (Bits (Fin L.params.ℓA × Fin L.params.k))).bind fun y => (unif L.params.Hash).bind fun H =>
  L.params.slotVectors.bind fun e => views X n φ real (simulatedStage
    (plant H (seed ⧺ y) (xs n) fun s => syndrome (extendedMatrix H (seed ⧺ y)) (e s)) (seed ⧺ y) ζ xs)

variable (L S) in
/-- The shape of the challenge, the final hash function, the uniform keys and the hash function. -/
def draws :
    Law (Shape L.params × L.params.Hash × (Fin S → Bits (Fin L.params.keyLength)) × L.params.Hash) :=
  (unif _).bind fun σ => (unif _).bind fun final => (unif _).bind fun random =>
    (unif _).map fun H => (σ, final, random, H)

def detachedViews : Law (View (L.queries.flagged m) (L.params.Challenge S)) :=
  (unif (Bits (Fin L.params.ℓA × Fin L.params.k))).bind fun y => (draws L S).map fun d =>
    detached X n φ real (seed ⧺ y) ζ xs d.1 d.2.1 d.2.2.1 d.2.2.2

/-- The number of other challenges with the salt of challenge `n`. -/
def clashes : ℝ := ∑ s, oneIf (s ≠ n ∧ xs s ∘ inl = xs n ∘ inl)

theorem clashes_nonneg : 0 ≤ clashes n xs := Finset.sum_nonneg fun _ _ => oneIf_nonneg _

/-- The allowance for another challenge with the same point or the same pre-key. -/
def slip : ℝ := 2 * (1 / 2 ^ 144 * clashes n xs) + 2 * (1 / 2 ^ 300)

theorem pr_same_point (size : Sizes L.params) :
    (unif (Bits (Fin L.params.m))).pr (fun μ => ¬ ∀ s, s ≠ n → xs s ≠ (xs n ∘ inl ⧺ μ)) ≤
      1 / 2 ^ 144 * clashes n xs := by
  simp only [not_forall, not_not, exists_prop]
  rw [clashes, Finset.mul_sum]
  exact (Law.pr_exists_le _ _).trans (Finset.sum_le_sum fun s _ =>
    pr_le_oneIf_mul (fun _ h => ⟨h.1, (congrArg (· ∘ inl) h.2 :)⟩)
      (le_trans (pr_bits_le fun _ _ a b => (congrArg (· ∘ inr) (a.2.symm.trans b.2) :))
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) size.le_m))))

theorem pr_same_preKey (hS : S ≤ 2 ^ 20) (keys : Fin S → Seed) :
    (unif Seed).pr (fun K => ¬ ∀ s, s ≠ n → keys s ≠ K) ≤ 1 / 2 ^ 300 := by
  simp only [not_forall, not_not, exists_prop]
  refine (Law.pr_exists_le_card_mul_const _ fun s => pr_bits_le fun _ _ a b => a.2.symm.trans b.2).trans ?_
  have : (S : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hS
  rw [Fintype.card_fin]
  linarith

/-- **The planted game is close to the detached game.** -/
theorem message_is_hidden (hL : L.IsSpecified) (hS : S ≤ 2 ^ 20)
    {E : QuantumProgram (L.queries.flagged m) (L.params.Challenge S) Unit} (hE : E.Within r) :
    Similar (slip n xs + (detachedViews X n φ.blind real seed ζ xs).ex fun u =>
        E.load u.1 (layerFactor r L.params.κ) (guessWeight (xs n ∘ inl)) u.2)
      (((newMessage n xs).bind (plantedViews X n φ real seed ζ)).ex fun u => E.accepts u.1 u.2)
      ((detachedViews X n φ.blind real seed ζ xs).ex fun u => E.accepts u.1 u.2) := by
  have size := sizes hL
  simp only [detachedViews, newMessage, plantedViews, Law.ex_bind, Law.ex_map, update_self]
  rw [(unif (Bits (Fin L.params.m))).ex_comm,
    ← (unif (Bits (Fin L.params.ℓA × Fin L.params.k))).ex_const (slip n xs), ← Law.ex_add]
  refine Similar.ex _ fun y => ?_
  generalize (seed ⧺ y : L.params.PublicKey) = pk
  let u (d : _ × _ × _ × _) := detached X n φ.blind real pk ζ xs d.1 d.2.1 d.2.2.1 d.2.2.2
  let ε (μ K) (d : Shape L.params × _ × _ × _) :=
    2 * oneIf (¬ ∀ s, s ≠ n → preKey (d.1.hash pk d.2.2.2) pk (xs s) ≠ K) +
      E.load (u d).1 (layerFactor r L.params.κ) (fun k q => pointWeight (xs n ∘ inl ⧺ μ) k q + 2 ^ 17 *
        oneIf (keyRead X (stageWith n pk ζ xs d.1 0 (d.1.hash pk d.2.2.2))
          (xs n ∘ inl ⧺ μ) k q = K)) (u d).2
  have each (μ K) : Similar (2 * oneIf (¬ ∀ s, s ≠ n → xs s ≠ (xs n ∘ inl ⧺ μ)) + (draws L S).ex (ε μ K))
      ((unif (Shape L.params)).ex fun σ => (unif L.params.Hash).ex fun H =>
        (views X n φ real (simulatedStage (σ.opened pk (xs n ∘ inl ⧺ μ) K (σ.hash pk H)) pk ζ
          (update xs n (xs n ∘ inl ⧺ μ)))).ex fun u => E.accepts u.1 u.2)
      ((draws L S).ex fun d => E.accepts (u d).1 (u d).2) := by
    by_cases other : ∀ s, s ≠ n → xs s ≠ (xs n ∘ inl ⧺ μ)
    · rw [oneIf_neg (not_not.2 other), mul_zero, zero_add]
      refine Similar.ex _ fun σ => ?_
      obtain ⟨write, same, key, eq⟩ := exists_rekeying X n real size pk K (σ.ciphertext (xs n ∘ inl))
      simp only [simulatedStage_opened n pk ζ xs σ size, views, Law.ex_bind, Law.ex_map]
      rw [Law.ex_congr _ fun H => eq (fun final random => E.accepts
        (flaggedBy X n φ (stageWith n pk ζ xs σ K (σ.opened pk (xs n ∘ inl ⧺ μ) K (σ.hash pk H))) final)
        ((stageWith n pk ζ xs σ K (σ.opened pk (xs n ∘ inl ⧺ μ) K (σ.hash pk H))).inputWith
          X final real random))
        (by rintro rfl _ _; rfl)]
      conv => arg 2; rw [Law.ex_comm]
      refine Similar.ex _ fun final => ?_
      conv => arg 2; rw [Law.ex_comm]
      exact Similar.ex _ fun random =>
        opening_unnoticed X n φ real pk ζ xs σ other (same final random) size rfl hE (key final random)
    · rw [oneIf_pos other, mul_one]
      refine (Similar.of_probabilities' (.ex fun _ => .ex fun _ => .ex fun _ => E.isProbability ..)
        (.ex fun _ => E.isProbability ..)).mono (le_add_of_nonneg_right (Law.ex_nonneg _ _ fun d => ?_))
      exact add_nonneg (mul_nonneg zero_le_two (oneIf_nonneg _))
        (E.load_nonneg _ _ (layerFactor_nonneg hE _) fun k q =>
          add_nonneg (pointWeight_nonneg _ k q) (mul_nonneg (by norm_num) (oneIf_nonneg _)))
  have all := Similar.ex (unif _) fun μ => Similar.ex (unif Seed) (each μ)
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul _ 2, Law.ex_comm _ (draws L S)] at all
  rw [← Law.ex_congr _ fun μ => planted_eq size pk (xs n ∘ inl ⧺ μ) fun G =>
    (views X n φ real (simulatedStage G pk ζ (update xs n (xs n ∘ inl ⧺ μ)))).ex
      fun u => E.accepts u.1 u.2] at all
  refine all.mono ?_
  rw [slip, add_assoc, ← (draws L S).ex_const (2 * (1 / 2 ^ 300)), ← Law.ex_add]
  refine add_le_add (mul_le_mul_of_nonneg_left (pr_same_point n xs size) zero_le_two)
    (Law.ex_mono _ fun d => ?_)
  simp only [ε, Law.ex_add, Law.ex_const, Law.ex_const_mul _ 2, E.ex_load]
  refine add_le_add (mul_le_mul_of_nonneg_left (pr_same_preKey n hS _) zero_le_two)
    (E.load_mono _ _ (layerFactor_nonneg hE _) fun k q => le_trans ?_ (le_guessWeight hL _ k q))
  rw [Law.ex_add]
  exact add_le_add le_rfl (Law.ex_mono _ fun μ => (Law.ex_const_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (pr_bits_le fun _ _ a b => a.symm.trans b) (by norm_num)))

end ShannonKEM.KEM.Planting
