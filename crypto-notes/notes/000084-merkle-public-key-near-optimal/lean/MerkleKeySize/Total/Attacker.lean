import MerkleKeySize.Total.Independence
import Shared.Probability.Part

/-!
# The attack on a non-adaptive recipient (Section 7)

In each round Eve queries the unrecorded point that Alice is most likely to know. With probability `1 / W` she first runs
Bob, so a round costs two queries on average. After a random number of rounds she invents an Alice, and outputs what that
Alice would output.
-/

noncomputable section
namespace MerkleKeySize.KEM
open Cryptography Record Real
open scoped Classical

/-- Two outputs that have the same random checksum are likely to be the same. -/
theorem pr_checksum_le {Ω Key : Type} [Finite Key] (μ : Law Ω) (K K' : Ω → Option Key) (k : ℕ) [NeZero k] :
    ((unif (Key → Fin k)).ex fun ψ => μ.pr fun ω => Agree ((K ω).map ψ) ((K' ω).map ψ)) ≤
      (μ.pr fun ω => Agree (K ω) (K' ω)) + 1 / k := by
  rw [← μ.ex_const (1 / k), μ.pr_eq, ← Law.ex_add]
  refine (Law.ex_comm ..).trans_le (μ.ex_mono fun ω => ?_)
  change ((unif _).pr fun ψ : Key → Fin k => Agree ((K ω).map ψ) ((K' ω).map ψ)) ≤ _
  generalize K ω = a, K' ω = b
  split_ifs with same
  · exact (Law.pr_le_one ..).trans (le_add_of_nonneg_right (by positivity))
  rcases a with _ | a
  · simp [Agree]
  rcases b with _ | b
  · simp [Agree]
  have ne : b ≠ a := by simpa [Agree, eq_comm] using same
  exact (isPart_update a).pr_le fun ψ => by simp [Agree, ne, pr_unif_eq]

variable {PK CT Key α : Type} {E : KEM PK CT Key} (S : E.AliceCoins → Finset E.Point) {W : ℕ}

/-- Query a point, if there is one. -/
def probe (x : Option E.Point) : Law (QueryAlg E.Point E.Value Unit) :=
  Law.pure (x.elim (.ret ()) fun x => .ask x fun _ => .ret ())

namespace State
variable (σ : E.State)

/-! ## One round -/

/-- The probability that `x` is an unrecorded point that Alice knows. -/
def weight (x : Option E.Point) : ℝ := σ.coins.pr fun r => ∃ z ∈ S r, σ.record z = none ∧ x = some z

/-- The unrecorded point that Alice is most likely to know. It can be `none` if she knows no such point. -/
def heaviest : Option E.Point := (Finite.exists_max (σ.weight S)).choose

/-- The paper's `θ(σ)`. -/
def maxWeight : ℝ := σ.weight S (σ.heaviest S)

theorem pr_mem_le_maxWeight (x : E.Point) (new : σ.record x = none) : σ.coins.pr (x ∈ S ·) ≤ σ.maxWeight S :=
  le_trans (Law.pr_mono _ fun _ h => ⟨x, h, new, rfl⟩) ((Finite.exists_max (σ.weight S)).choose_spec (some x))

/-- The state after one round: run Bob with probability `1 / W`, and then query the heaviest point. -/
def round (W : ℕ) : Law E.State := do
  let runBob ← coin (1 / W)
  let σ' ← (if runBob then σ.next σ.encryption else Law.pure σ)
  σ'.next (probe (σ.heaviest S))

/-- To bound a mean after a round, bound it after the probe, and then after the run of Bob. -/
theorem ex_round_le {φ ψ : E.State → ℝ} {c : ℝ} (probed : ∀ σ' : E.State, (σ'.next (probe (σ.heaviest S))).ex φ ≤ ψ σ')
    (run : (σ.next σ.encryption).ex ψ ≤ c) : (σ.round S W).ex φ ≤ 1 / W * c + (1 - 1 / W) * ψ σ := by
  have h0 : (0 : ℝ) ≤ 1 / W := by positivity
  have h1 : (1 / W : ℝ) ≤ 1 := by simpa using Nat.cast_inv_le_one (α := ℝ) W
  exact (ex_coin h0 h1 _).trans_le (add_le_add (mul_le_mul_of_nonneg_left ((Law.ex_mono _ probed).trans run) h0)
    (mul_le_mul_of_nonneg_left (probed σ) (sub_nonneg.2 h1)))

theorem ex_round_agreement : (σ.round S W).ex agreement = σ.agreement := by
  simp only [round, Law.bind_eq, Law.ex_bind, ex_next_agreement]
  exact (Law.ex_congr _ fun runBob => by cases runBob <;> simp [ex_next_agreement]).trans (Law.ex_const _ σ.agreement)

theorem noticed_add_ex_round_potential : σ.noticed σ.encryption / W + (σ.round S W).ex potential ≤ σ.potential := by
  have := σ.ex_round_le S (W := W) (fun σ' => σ'.ex_next_potential_le _)
    (eq_sub_of_add_eq' (σ.noticed_add_ex_next_potential _)).le
  rw [div_eq_mul_one_div]
  linarith

/-- The mean number of unrecorded points that Alice knows, not counting `except`. -/
def unrecorded (except : Option E.Point := none) : ℝ :=
  σ.posterior.ex fun w => ((S w.1).filter fun z => σ.record z = none ∧ except ≠ some z).card

/-- A probe finds one of Alice's points with probability `θ(σ)`. -/
theorem maxWeight_add_ex_round_unrecorded : σ.maxWeight S + (σ.round S W).ex (·.unrecorded S) ≤ σ.unrecorded S := by
  have next {β : Type} (σ : E.State) (Z : Law (QueryAlg E.Point E.Value β)) x : (σ.next Z).ex (·.unrecorded S x) = _ :=
    σ.ex_next_posterior Z fun _ L w => ((S w.1).filter fun z => L z = none ∧ x ≠ some z).card
  have probed x (σ' : E.State) : (σ'.next (probe x)).ex (·.unrecorded S) ≤ σ'.unrecorded S x := by
    rw [next]
    refine σ'.posterior.ex_mono fun w => Nat.cast_le.2 (Finset.card_le_card fun z => ?_)
    cases x <;> simp +contextual [add_eq_none, eq_comm (b := z)]
  have run x : (σ.next σ.encryption).ex (·.unrecorded S x) ≤ σ.unrecorded S x := by
    rw [next]
    refine Law.ex_le_const _ fun A => Law.ex_mono _ fun w => Nat.cast_le.2 (Finset.card_le_card fun z => ?_)
    simp +contextual [add_eq_none]
  have found x : σ.weight S x + σ.unrecorded S x ≤ σ.unrecorded S := by
    rw [weight, coins, Law.pr_map, Law.pr_eq, unrecorded, ← Law.ex_add]
    refine Law.ex_mono _ fun w => ?_
    have sub : ((S w.1).filter fun z => σ.record z = none ∧ x ≠ some z) ⊆
      (S w.1).filter fun z => σ.record z = none ∧ none ≠ some z := fun z => by simp +contextual
    split_ifs with hit
    · obtain ⟨z, hz⟩ := hit
      rw [add_comm]
      exact_mod_cast Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨z, by simp [hz]⟩)
    · exact (zero_add _).trans_le (Nat.cast_le.2 (Finset.card_le_card sub))
  rw [maxWeight]
  linarith [σ.ex_round_le S (W := W) (probed _) (run _), found (σ.heaviest S)]

/-! ## The invented Alice -/

/-- The invented Alice matches a checksum with `k` values nearly as often as the real one. If the checksum is a random
function of the key, then to match it she has to find the key, except with probability `1 / k`. -/
theorem agreement_le_value_zero [Fintype CT] [Finite Key] [Nonempty Key]
    (covers : ∀ r O ct, ∀ x ∈ E.aliceQueries O r ct, x ∈ S r) (k : ℕ) [NeZero k] :
    σ.agreement ≤ σ.value 0 + 1 / k + 2 * √(σ.noticed σ.encryption / 2) +
      √(σ.maxWeight S * log (Fintype.card (CT × Option (Fin k))) / 2) := by
  have gen r : DependsOn ((E.gen r).run ·) (S r) := fun _ O e => QueryAlg.run_congr fun x hx =>
    e x (covers r O ((E.enc σ.pk (Classical.arbitrary _)).run O).1 x (List.mem_append_left _ hx))
  have dec r ct : DependsOn (fun O => E.decapsulate (r, O) ct) (S r) := fun _ O e => by
    simp only [decapsulate, gen r e]
    exact QueryAlg.run_congr fun x hx => e x (covers r O ct x (List.mem_append_right _ hx))
  let matched (ψ : Key → Fin k) (w' : E.World) := σ.chance fun _ bob => Agree (bob.2.map ψ) ((E.decapsulate w' bob.1).map ψ)
  have independent (ψ : Key → Fin k) : σ.agreement ≤ σ.posterior.ex (matched ψ) + _ + _ := le_trans
    (Law.ex_mono _ fun w => Law.pr_mono _ fun ω h => ⟨by simpa using h.1, congrArg (Option.map ψ) h.2⟩)
    (σ.chance_le_of_independent (S := S) (θ := σ.maxWeight S) (Law.pr_nonneg ..) (σ.pr_mem_le_maxWeight S)
      (fun r O O' e => by simp only [Yields, publicKey, gen r e]) (fun bob => (bob.1, bob.2.map ψ))
      (fun y w => Agree y.2 ((E.decapsulate w y.1).map ψ)) fun r y O O' e => by simp only [dec r _ e])
  have checksum w' : ((unif (Key → Fin k)).ex fun ψ => matched ψ w') ≤ σ.value 0 + 1 / k := by
    refine le_trans ?_ (add_le_add (σ.success_le_value (n := 0)
      (Eve := fun ct => .ret ((E.decapsulate w' ct).getD (Classical.arbitrary Key))) fun _ _ => le_rfl) le_rfl)
    let bob := σ.posterior.bind fun w => law fun ω => (E.enc σ.pk ω).run w.2
    exact (pr_checksum_le bob Prod.snd (E.decapsulate w' ·.1) k).trans
      (add_le_add (bob.pr_mono fun _ => Agree.eq_some_getD _) le_rfl)
  obtain ⟨ψ, hψ⟩ := (unif (Key → Fin k)).exists_le_ex fun ψ => σ.posterior.ex (matched ψ)
  linarith [independent ψ, (hψ.trans_eq (Law.ex_comm ..)).trans (Law.ex_le_const _ checksum)]

end State

/-! ## All the rounds -/

/-- A round costs two queries on average. So a bound on Eve's success that is affine in her queries applies with `2j`
queries to `j` rounds. -/
theorem ex_rounds_value_le [Nonempty Key] (hW : E.QueriesAtMost W) (pos : 0 < W) {rate base : ℝ}
    (bound : ∀ T : ℕ, E.start.ex (·.value T) ≤ T * rate + base) (j n : ℕ) :
    (E.start.steps (·.round S W) j).ex (·.value n) ≤ (2 * j + n) * rate + base := by
  induction j generalizing n with
  | zero => simpa using bound n
  | succ j ih =>
    have h1 : (0 : ℝ) ≤ 1 - 1 / W := by simpa using Nat.cast_inv_le_one (α := ℝ) W
    have one (x : Option E.Point) : ∀ A ∈ (probe x).support, ∀ O, (A.asked O).length ≤ 1 := by cases x <;> simp [probe]
    calc _ ≤ (E.start.steps (·.round S W) j).ex fun σ => 1 / W * σ.value (W + (1 + n)) + (1 - 1 / W) * σ.value (1 + n) :=
          Law.ex_mono _ fun σ : E.State => σ.ex_round_le S (fun σ' => σ'.ex_next_value_le (one _) n)
            (σ.ex_next_value_le (σ.encryption_queries hW) _)
      _ ≤ 1 / W * ((2 * j + (W + (1 + n) : ℕ)) * rate + base) + (1 - 1 / W) * ((2 * j + (1 + n : ℕ)) * rate + base) := by
          rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
          gcongr _ * ?_ + _ * ?_ <;> exact ih _
      _ = _ := by push_cast; field_simp; ring

/-- **The attack, with fewer than `n` rounds and a checksum with `k` values.** The public key has `G` nats, and the
ciphertext with the checksum has `G'`. -/
theorem nonAdaptive_attack [Fintype PK] [Fintype CT] [Finite Key] [Nonempty Key] (hW : E.QueriesAtMost W)
    (nonAdaptive : E.NonAdaptiveAlice W) (pos : 0 < W) {rate base : ℝ}
    (bound : ∀ T : ℕ, E.start.ex (·.value T) ≤ T * rate + base) (n k : ℕ) [NeZero n] [NeZero k] {G G' : ℝ}
    (hG : log (Fintype.card PK) = G) (hG' : log (Fintype.card (CT × Option (Fin k))) = G') :
    E.agreement ≤ (n - 1) * rate + base + 1 / k + √(5 * (G + G') * W / (2 * n)) := by
  choose S small covers using nonAdaptive
  set D := stopAtRandom E.start (·.round S W) n
  have G0 : 0 ≤ G := hG ▸ log_natCast_nonneg _
  have G0' : 0 ≤ G' := hG' ▸ log_natCast_nonneg _
  have agreement : D.ex State.agreement = E.agreement :=
    (ex_stopAtRandom_eq (fun σ : E.State => σ.ex_round_agreement S) n).trans ex_start_agreement
  have value : D.ex (·.value 0) ≤ (n - 1) * rate + base := by
    refine ((unif (Fin n)).ex_mono fun j => ex_rounds_value_le S hW pos bound j 0).trans_eq ?_
    simp only [Law.ex_add, Law.ex_mul_const, Law.ex_const_mul, Law.ex_const, ex_unif_fin_val]
    ring
  -- The oracle looks fresh to Bob.
  have fresh : (D.ex fun σ => √(σ.noticed σ.encryption / 2)) ≤ √(G / n * W / 2) := by
    refine ex_sqrt_half_le D (fun σ => σ.noticed_nonneg _) ((div_le_iff₀ (Nat.cast_pos.2 pos)).1 ?_)
    rw [← Law.ex_div_const]
    exact (ex_stopAtRandom_le_div State.potential_nonneg (fun σ => σ.noticed_add_ex_round_potential S) n).trans
      (by gcongr; exact hG ▸ ex_start_potential_le)
  -- No unrecorded point is likely to be known to Alice.
  have light : (D.ex fun σ => √(σ.maxWeight S * G' / 2)) ≤ √(W / n * G' / 2) := by
    refine ex_sqrt_half_le D (fun σ => mul_nonneg (Law.pr_nonneg ..) G0') ?_
    rw [Law.ex_mul_const]
    refine mul_le_mul_of_nonneg_right ((ex_stopAtRandom_le_div (Φ := (·.unrecorded S))
      (fun _ => Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _) (fun σ => σ.maxWeight_add_ex_round_unrecorded S) n).trans ?_) G0'
    gcongr
    exact Law.ex_le_const _ fun σ => Law.ex_le_const _ fun w => Nat.cast_le.2 ((Finset.card_filter_le ..).trans (small _))
  have cauchySchwarz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 2 * √x + √y ≤ √(5 * (x + y)) :=
    le_sqrt_of_sq_le (by linarith [sq_sqrt hx, sq_sqrt hy, sq_nonneg (√x - 2 * √y)])
  have decrypts := D.ex_mono fun σ => σ.agreement_le_value_zero S covers k
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, hG'] at decrypts
  rw [show 5 * (G + G') * W / (2 * n) = 5 * (G / n * W / 2 + W / n * G' / 2) by ring]
  linarith [cauchySchwarz (x := G / n * W / 2) (y := W / n * G' / 2) (by positivity) (by positivity)]

end MerkleKeySize.KEM
