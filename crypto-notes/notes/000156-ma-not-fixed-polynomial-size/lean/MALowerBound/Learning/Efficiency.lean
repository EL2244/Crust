import MALowerBound.Learning.Learner

/-!
# The cost of the learner (Proposition 8.4, parts (a) and (b))

The coins of the learner are written in `r = O(M² log² q)` bits, its sample points are computed from them in polynomial
time, and it runs in polynomial time with nonadaptive queries to NP. We use a second round of queries where the paper
uses Sudan's algorithm. This costs nothing, since two rounds can be merged into one (`ByCensus.bind`).
-/

noncomputable section

namespace MALowerBound

open Complexity Finset Prediction

variable {𝔽 : BinaryFields} {A O : Lang}

/-! ## The coins as a string of bits -/

/-- The field elements that make up the coins: the entries of two seeds, and the time and two points of each curve. -/
abbrev CoinIndex (𝔽 : BinaryFields) (π : Parameters) : Type :=
  (Bool × 𝔽 (π.M * (π.κ + 1)).log2 × Fin π.M) ⊕ (Fin π.N × Option (Bool × Fin π.M))

/-- The coins that consist of the elements `c`. -/
def Coins.ofElements (π : Parameters) (c : CoinIndex 𝔽 π → 𝔽 π.κ) : Coins 𝔽 π :=
  ((fun row i => c (.inl (false, row, i)), fun row i => c (.inl (true, row, i))),
    fun n => (c (.inr (n, none)), fun i => c (.inr (n, some (false, i))), fun i => c (.inr (n, some (true, i)))))

/-- The number of the coin that is the bit `b` of the element `k`. -/
def coinNumber (π : Parameters) (k : CoinIndex 𝔽 π) (b : Fin (π.κ + 1)) : ℕ :=
  letI : BEq (CoinIndex 𝔽 π × Fin (π.κ + 1)) := instBEqOfDecidableEq
  (allOf (CoinIndex 𝔽 π × Fin (π.κ + 1))).idxOf (k, b)

/-- The coins that a string of bits spells. -/
def Coins.ofBits (𝔽 : BinaryFields) (π : Parameters) (w : List Bool) : Coins 𝔽 π :=
  .ofElements π fun k => 𝔽.bits.symm fun b => w.getD (coinNumber π k b) false

/-- The learner takes exactly `r` random bits. -/
theorem Coins.card_eq (π : Parameters) : Nat.card (Coins 𝔽 π) = 2 ^ π.r := by
  have field (κ : ℕ) : Nat.card (𝔽 κ) = 2 ^ (κ + 1) := by simp
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, field, ← pow_mul, ← pow_add, Parameters.r]
  exact congrArg _ (by ring)

/-- All coins are spelled by strings of `r` bits. -/
theorem Coins.exists_ofBits {π : Parameters} (ρ : Coins 𝔽 π) : ∃ w, w.length = π.r ∧ Coins.ofBits 𝔽 π w = ρ := by
  obtain ⟨c, rfl⟩ : ∃ c, Coins.ofElements π c = ρ := ⟨fun
    | .inl (false, row, i) => ρ.1.1 row i
    | .inl (true, row, i) => ρ.1.2 row i
    | .inr (n, none) => (ρ.2 n).1
    | .inr (n, some (false, i)) => (ρ.2 n).2.1 i
    | .inr (n, some (true, i)) => (ρ.2 n).2.2 i, rfl⟩
  refine ⟨(allOf (CoinIndex 𝔽 π × Fin (π.κ + 1))).map fun k => 𝔽.bits (c k.1) k.2, ?_,
    congrArg _ (funext fun k => ?_)⟩
  · simp [Parameters.r, mul_assoc]
  · simp only [coinNumber, @getD_map_idxOf _ _ instBEqOfDecidableEq _ _ _ (mem_allOf _), Equiv.symm_apply_apply]

/-! ## Running times -/

variable {α : Type} {e : α → Tree} {π : α → Parameters} {ρ : ∀ a, Coins 𝔽 (π a)}

@[ptime] theorem ptime_coinNumber {k : ∀ a, CoinIndex 𝔽 (π a)} {b : ∀ a, Fin ((π a).κ + 1)} (hπ : PTime e π)
    (hk : PTime e k) (hb : PTime e b) : PTime e fun a => coinNumber (π a) (k a) (b a) :=
  .idxOf (hk.pair hb) (by unfold CoinIndex; ptime)

@[ptime] theorem Coins.ptime_ofBits {w : α → List Bool} (hπ : PTime e π) (hw : PTime e w) :
    PTime e fun a => Coins.ofBits 𝔽 (π a) (w a) := by
  unfold Coins.ofBits Coins.ofElements
  ptime

@[ptime] theorem ptime_seed {line : ∀ a, Seed 𝔽 (π a).M (π a).κ × Seed 𝔽 (π a).M (π a).κ} {k : α → ℕ} (hπ : PTime e π)
    (hl : PTime e line) (hk : PTime e k) : PTime e fun a => seed (π a) (line a) (k a) := by
  unfold seed
  ptime

@[ptime] theorem ptime_placeNumber {S : α → ℕ} {s : ∀ a, Place (S a)} (hS : PTime e S) (hs : PTime e s) :
    PTime e fun a => placeNumber (s a) := by
  unfold placeNumber
  ptime

/-- **Proposition 8.4(a).** The sample points are computed in polynomial time. -/
@[ptime] theorem ptime_samples (hπ : PTime e π) (hρ : PTime e ρ) : PTime e fun a => samples (π a) (ρ a) := by
  unfold samples
  ptime

variable {table : ∀ a, List (𝔽 (π a).κ)} {p : ∀ a, Point 𝔽 (π a)}

@[ptime] theorem ptime_lookUp (hπ : PTime e π) (hρ : PTime e ρ) (ht : PTime e table) (hp : PTime e p) :
    PTime e fun a => lookUp (π a) (ρ a) (table a) (p a) := by
  unfold lookUp
  ptime

@[ptime] theorem ptime_curve {ω : ∀ a, Curve (𝔽 (π a).κ) (π a).M} {t : ∀ a, 𝔽 (π a).κ} (hπ : PTime e π) (hp : PTime e p)
    (hω : PTime e ω) (ht : PTime e t) : PTime e fun a => curve (p a) (ω a) (t a) := by
  unfold curve
  ptime

/-! ## The queries -/

/-- The first round of queries compiles the lists. -/
theorem byCensus_pooled (hA : A ∈ PWith {O}) (hπ : PTime e π) (hρ : PTime e ρ) (ht : PTime e table) (hp : PTime e p) :
    ByCensus O e fun a => pooled A (π a) (ρ a).1 (lookUp (π a) (ρ a) (table a)) (p a) := by
  have lists : ByCensus O e fun a (i : Fin (π a).R × Place (π a).S) => predict A (π a) (lookUp (π a) (ρ a) (table a))
      (writePoint (seed (π a) (ρ a).1 i.1) (placeNumber i.2) (p a)) i.2 :=
    .table (by ptime) (byCensus_shortList hA (by ptime) (by ptime) (by ptime) (by ptime))
  exact lists.apply fun _ L => univ.biUnion L

open Classical in
/-- The second round decodes them. The witness for a value is the list of coefficients of a polynomial. -/
theorem byCensus_decode {D G : α → ℕ} {t₀ v : ∀ a, 𝔽 (π a).κ} {Λ : ∀ a, 𝔽 (π a).κ → Finset (𝔽 (π a).κ)}
    (hπ : PTime e π) (hD : PTime e D) (hG : PTime e G) (ht : PTime e t₀) (hv : PTime e v) (hΛ : PTime e Λ) :
    ByCensus O e fun a => decode (D a) (G a) (t₀ a) (v a) (Λ a) := by
  refine .filter (by ptime) (.ask (.congr (PIn.exists_bounded (PDec.pIn ?_)) fun _ => exists_fits_iff ..))
  simp only [chanceHits, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  ptime

/-- The two rounds for one curve. -/
theorem byCensus_vote {ω : ∀ a, Curve (𝔽 (π a).κ) (π a).M} (hA : A ∈ PWith {O}) (hπ : PTime e π) (hρ : PTime e ρ)
    (ht : PTime e table) (hp : PTime e p) (hω : PTime e ω) :
    ByCensus O e fun a => vote A (π a) (ρ a).1 (lookUp (π a) (ρ a) (table a)) (p a) (ω a) := by
  have lists : ByCensus O e fun a t => pooled A (π a) (ρ a).1 (lookUp (π a) (ρ a) (table a)) (curve (p a) (ω a) t) :=
    .table (by ptime) (byCensus_pooled hA (by ptime) (by ptime) (by ptime) (by ptime))
  exact lists.bind (fun a => decode ((π a).D + 1) (2 * (π a).T) (ω a).1 (lookUp (π a) (ρ a) (table a) (ω a).2.1))
    (byCensus_decode (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime))

/-- **Proposition 8.4(b).** The learner runs in polynomial time with nonadaptive queries to NP. -/
theorem byCensus_learn (hA : A ∈ PWith {O}) (hπ : PTime e π) (hρ : PTime e ρ) (ht : PTime e table) (hp : PTime e p) :
    ByCensus O e fun a => learn A (π a) (ρ a) (table a) (p a) := by
  have votes : ByCensus O e fun a n => vote A (π a) (ρ a).1 (lookUp (π a) (ρ a) (table a)) (p a) ((ρ a).2 n) :=
    .table (by ptime) (byCensus_vote hA (by ptime) (by ptime) (by ptime) (by ptime) (by ptime))
  exact votes.apply (fun a => majority (π a)) (by unfold majority; ptime)

end MALowerBound
