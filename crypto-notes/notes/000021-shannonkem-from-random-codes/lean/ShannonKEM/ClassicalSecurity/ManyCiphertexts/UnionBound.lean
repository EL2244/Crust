import ShannonKEM.ClassicalSecurity.ManyCiphertexts.QueriesBySalt
import ShannonKEM.ClassicalSecurity.LocatingErrors.Solver
/-!
# Hits are rare, for many keys and ciphertexts

A hit belongs to some challenge, and that challenge to some key. We take a union bound over both.

1. One key becomes a uniform matrix, once for all its ciphertexts.
2. Under that key, one ciphertext becomes a uniform string.
3. Its message is now hidden, and only the queries with its salt can guess it.
4. The ciphertext becomes real again, which hardly lowers the number of these queries. So the numbers
   for all challenges refer to the same run, and can be added up.

Steps 1, 2 and 4 each use a square-root bound `√p ≤ √p' + √ε`, in the form `p ≤ (1 + k) p' + (1 + 1/k) ε`.
Its free weight is called `k`, `ν` and `κ` in these steps. The result is `hit_le_of_rootBounds`.
-/
noncomputable section
namespace ShannonKEM.Basic.Search
open Classical Sum
open ShannonKEM.Search (RootBound)
open Function (update)
attribute [local irreducible] avg
variable {Hard : ℕ → ℕ → ℕ → ℕ → Prop} {P : Shape} {Θ A B : Type} {U S T' n r Φ G Wmax W : ℕ} {k μ : ℚ}

/-! ## The square-root bound for a key and for a ciphertext -/

section
variable (dest : Fin S → Fin U) (encoded : Fin S → Cells P) {g : (Fin U → KeyMatrix P) → (Fin S → CiphertextMatrix P) → ℚ}
  (canRun : SolverCanRun Hard P U S T' g)
include canRun

/-- A test accepts hardly more often if key `u` is real than if it is a uniform matrix. The solver makes
all ciphertexts itself. -/
theorem realKey_le (root : RootBound ⟨P.k1, 0, P.k2, P.ta, P.la⟩ n r Φ G Wmax) (hW : 0 < W ∧ W ≤ Wmax)
    (hard : Hard W n r P.ta) (sizes : 0 < P.k1 ∧ 0 < P.k2) (k_pos : 0 < k) (N0 u f) :
    (avg fun A => avg fun e => g (update N0 u (pub A e)) (challengeMatrices dest encoded (update N0 u (pub A e)) f)) ≤
      (1 + k) * (avg fun N => g (update N0 u N) (challengeMatrices dest encoded (update N0 u N) f)) +
        (1 + k⁻¹) * (Φ * (T' + G) / W) := by
  -- The solver's input is the transpose of `Â`.
  have keys := hasM_update (V := vec id) N0 u
    (N := fun (x : (Fin P.k1 ⊕ Fin 0) × Row P → Bit) i j => x (inl j, i))
    fun i j => .inl ⟨(inl j, i), rfl⟩
  have transpose (ι : Type) [Finite ι] := unif_flip.comp
    (unif_restrict (X := ι → Bit) (e := (inl : Fin P.k1 → Fin P.k1 ⊕ Fin 0)) fun _ _ => inl.inj)
  obtain ⟨Ω, _, _, test, staysHard, accepts⟩ :=
    canRun (inl ⟨0, sizes.1⟩, inl ⟨0, sizes.2⟩) hard _ _ keys (challengeBit_cost dest encoded keys f)
  have bound := (root hW.1 hW.2 staysHard).le_weighted_sum
    (avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _) (by positivity) k_pos
  simp only [accepts] at bound
  rw [← transpose (Fin P.k2), ← transpose (Row P)]
  refine le_of_eq_of_le (avg_congr fun C => avg_congr fun e => ?_) bound
  refine congrArg (fun N => g (update N0 u N) (challengeMatrices dest encoded (update N0 u N) f)) (funext fun i => ?_)
  cases i <;> rfl

/-- Under a uniform key, a test accepts hardly more often if ciphertext `s` is real than if it is a uniform
string. -/
theorem realCiphertext_le (root : RootBound ⟨P.k2, P.la, P.k1, P.tb, P.lb⟩ n r Φ G Wmax)
    (hW : 0 < W ∧ W ≤ Wmax) (hard : Hard W n r P.tb) (sizes : 0 < P.k1 ∧ 0 < P.k2) (k_pos : 0 < k)
    (N0 f s) :
    (avg fun N => avg fun w =>
      g (update N0 (dest s) N) (challengeMatrices dest encoded (update N0 (dest s) N) (update f s w))) ≤
    (1 + k) * (avg fun N => avg fun z =>
      g (update N0 (dest s) N) (update (challengeMatrices dest encoded (update N0 (dest s) N) f) s z)) +
      (1 + k⁻¹) * (Φ * (T' + G) / W) := by
  -- The solver's input is `Â` with further columns, to which it adds the encoded message.
  have keys := hasM_update (V := vec id) N0 (dest s)
    (N := fun (x : Row P × (Fin P.k1 ⊕ Fin P.lb) → Bit) i j => x (i, inl j))
    fun i j => .inl ⟨(i, inl j), rfl⟩
  obtain ⟨Ω, _, _, test, staysHard, accepts⟩ := canRun (inl ⟨0, sizes.2⟩, inl ⟨0, sizes.1⟩) hard _
    (fun x => update (challengeMatrices dest encoded (update N0 (dest s) fun i j => x (i, inl j)) f) s
      fun j i => x (i, inr j) + encoded s j i) keys fun s' j i => by
      rcases eq_or_ne s' s with rfl | other
      · simp only [Function.update_self]
        exact C1.un (· + encoded s' j i) (Has.c1 (.inl ⟨(i, inr j), rfl⟩))
      · simp only [Function.update_of_ne other]
        exact challengeBit_cost dest encoded keys f s' j i
  have bound := (root hW.1 hW.2 staysHard).le_weighted_sum
    (avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _) (by positivity) k_pos
  simp only [accepts] at bound
  rw [avg_appendColumns] at bound
  refine le_of_eq_of_le ?_ (bound.trans_eq (congrArg ((1 + k) * · + _) ?_))
  · -- If these columns are syndromes, the ciphertext is real.
    refine avg_congr fun N => avg_congr fun w => congrArg (g _) (funext fun s' => ?_)
    rcases eq_or_ne s' s with rfl | other
    · simp only [challengeMatrices, Function.update_self]
      funext j i
      cases i <;> exact add_right_comm (G := Bit) ..
    · simp only [challengeMatrices, Function.update_of_ne other]
      rfl
  · -- If they are uniform, they are a one-time pad.
    exact avg_congr fun N => Unif.of_inj (φ := fun z : CiphertextMatrix P => z + encoded s) (fun _ _ => add_right_cancel)
      fun z => g (update N0 (dest s) N) (update (challengeMatrices dest encoded (update N0 (dest s) N) f) s z)

end

/-! ## One challenge under a uniform key

We watch challenge `s`, and fix the other keys `N0` and the vectors `f` of the other ciphertexts. The
sampler `drawSender` gives the sender's vectors, and `code s` encodes the message of challenge `s`. -/

section
variable (dest : Fin S → Fin U) (code : Fin S → Msg P → Cells P) (drawSender : B → Noise P)
  (N0 : Fin U → KeyMatrix P) (f : Fin S → Noise P) (s : Fin S)

/-- The mean of `g` over the messages, a uniform key, and a real ciphertext `s`. -/
def meanIfReal (g : (Fin S → Msg P) → (Fin U → KeyMatrix P) → (Fin S → CiphertextMatrix P) → ℚ) : ℚ :=
  avg fun y => avg fun N => avg fun m => g m (update N0 (dest s) N)
    (challengeMatrices dest (fun s => code s (m s)) (update N0 (dest s) N) (update f s (drawSender y)))

/-- The same, with a uniform string as ciphertext `s`. -/
def meanIfUniform (g : (Fin S → Msg P) → (Fin U → KeyMatrix P) → (Fin S → CiphertextMatrix P) → ℚ) : ℚ :=
  avg fun m => avg fun N => avg fun z => g m (update N0 (dest s) N)
    (update (challengeMatrices dest (fun s => code s (m s)) (update N0 (dest s) N) f) s z)

variable {Q : HitTest Hard P U S T'} {c : ℚ} (Y : SaltCount Q n μ c)

/-- A uniform ciphertext hides its message, so a hit is a lucky guess. -/
theorem meanIfUniform_hit_le : meanIfUniform dest code N0 f s (Q.hitChance · (· = s)) ≤
    (∑ i, meanIfUniform dest code N0 f s fun _ => Y.carries i s) * (c * ((2 : ℚ) ^ P.lm)⁻¹) := by
  simp only [meanIfUniform, ← avg_sum, ← avg_mul']
  -- Draw the message of `s` afresh, and last.
  rw [avg_set s]
  refine avg_le fun m => ?_
  simp only [avg_comm (α := Msg P)]
  refine avg_le fun N => avg_le fun z => le_of_eq_of_le ?_ (Y.guess m _ _ s)
  refine avg_congr fun message => congrArg _ (funext fun s' => ?_)
  by_cases replaced : s' = s <;> simp only [Function.update_apply, challengeMatrices, replaced, ite_true, ite_false]

/-- Steps 2 to 4: the hits on a real ciphertext are bounded by the queries with its salt. Here `cb` is the
bias of the sampler, and `ε` the loss of the square-root bound. -/
theorem meanIfReal_hit_le [Finite B] [Nonempty B] {cb ν κ ε : ℚ} (c_nonneg : 0 ≤ c) (bias : 1 ≤ cb)
    (ν_pos : 0 < ν) (κ_pos : 0 < κ)
    (looksUniform : ∀ g : (Fin S → Msg P) → (Fin U → KeyMatrix P) → (Fin S → CiphertextMatrix P) → ℚ,
      (∀ m N ct, 0 ≤ g m N ct) → (∀ m, SolverCanRun Hard P U S T' (g m)) → ∀ weight > 0,
      meanIfReal dest code drawSender N0 f s g ≤
        cb * ((1 + weight) * meanIfUniform dest code N0 f s g + (1 + weight⁻¹) * ε)) :
    meanIfReal dest code drawSender N0 f s (Q.hitChance · (· = s)) ≤
      cb * ((1 + ν) * (c * ((2 : ℚ) ^ P.lm)⁻¹)) *
        meanIfReal dest code drawSender N0 f s (fun _ N ct => ∑ i, Y.carries i s N ct) +
      cb * ((1 + ν) * ((cb * (1 + κ) - 1 + cb * ((1 + κ⁻¹) * ε)) * n * (c * ((2 : ℚ) ^ P.lm)⁻¹)) +
        (1 + ν⁻¹) * ε) := by
  -- For step 4, apply the square-root bound to the event that a query does *not* carry the salt.
  have complement {x y e : ℚ} (y_nonneg : 0 ≤ y) (h : 1 - x ≤ cb * ((1 + κ) * (1 - y) + e)) :
      y ≤ x + (cb * (1 + κ) - 1 + cb * e) := by
    have : 0 ≤ cb * κ * y := by positivity
    linarith [le_mul_of_one_le_left y_nonneg bias]
  have oneQuery (i) : (meanIfUniform dest code N0 f s fun _ => Y.carries i s) ≤
      (meanIfReal dest code drawSender N0 f s fun _ => Y.carries i s) +
        (cb * (1 + κ) - 1 + cb * ((1 + κ⁻¹) * ε)) := by
    refine complement
      (avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => (Y.bounded ..).1) ?_
    simpa only [meanIfReal, meanIfUniform, avg_sub, avg_const] using
      looksUniform (fun _ N ct => 1 - Y.carries i s N ct) (fun _ _ _ => sub_nonneg.2 (Y.bounded ..).2)
        (fun _ => Y.canRun i s) κ κ_pos
  have queries : (∑ i, meanIfUniform dest code N0 f s fun _ => Y.carries i s) ≤
      meanIfReal dest code drawSender N0 f s (fun _ N ct => ∑ i, Y.carries i s N ct) +
        (cb * (1 + κ) - 1 + cb * ((1 + κ⁻¹) * ε)) * n := by
    refine (Finset.sum_le_sum fun i _ => oneQuery i).trans_eq ?_
    rw [Finset.sum_add_distrib, sum_const_eq_mul_card, Nat.card_fin]
    simp only [meanIfReal, avg_sum]
  have guesses := (meanIfUniform_hit_le dest code N0 f s Y).trans
    (mul_le_mul_of_nonneg_right queries (by positivity))
  have hits := looksUniform (Q.hitChance · (· = s)) (Q.nonneg · _) (Q.canRun · _) ν ν_pos
  linarith only [hits, mul_le_mul_of_nonneg_left guesses (show 0 ≤ cb * (1 + ν) by positivity)]

end

/-! ## All challenges

The attacker and the encodings may depend on further randomness `θ`. -/

section
variable (dest : Fin S → Fin U) (encoded : Θ → Fin S → Msg P → Cells P) (drawSender : B → Noise P)

/-- The mean of `g` over real ciphertexts of uniform messages, for the keys `N`. -/
def meanForKeys (g : Θ → (Fin S → Msg P) → (Fin U → KeyMatrix P) → (Fin S → CiphertextMatrix P) → ℚ) (N : Fin U → KeyMatrix P) : ℚ :=
  avg fun θ => avg fun f : Fin S → B => avg fun m =>
    g θ m N (challengeMatrices dest (fun s => encoded θ s (m s)) N fun s => drawSender (f s))

/-- The key and the vectors of one challenge can be drawn last. -/
theorem avg_meanForKeys [Fintype B] [Nonempty B] (g N0 s) :
    (avg fun N => meanForKeys dest encoded drawSender g (update N0 (dest s) N)) =
      avg fun θ => avg fun f : Fin S → B => meanIfReal dest (encoded θ) drawSender N0 (drawSender ∘ f) s (g θ) := by
  unfold meanForKeys meanIfReal
  rw [avg_comm]
  refine avg_congr fun θ => ?_
  rw [avg_comm, avg_set s]
  simp only [← Function.comp_update]
  rfl

/-- A bound for each value of the other keys, and for uniform secret vectors of key `u`, holds for sampled
keys up to the bias of the sampler. -/
theorem sampledKeys_le [Fintype A] [Nonempty A] {ca bound : ℚ} {drawKey : A → Secret P}
    (sampler : Scheme.NearlyUniform ca drawKey) (bias : 0 ≤ ca) {F : (Fin U → KeyMatrix P) → ℚ}
    (F_nonneg : ∀ N, 0 ≤ F N) (u : Fin U)
    (uniform : ∀ N0, (avg fun M => avg fun e => F (update N0 u (pub M e))) ≤ bound) :
    (avg fun M : Fin U → _ => avg fun e : Fin U → A => F fun u => pub (M u) (drawKey (e u))) ≤
      ca * bound := by
  rw [avg_set u]
  refine avg_le_const fun M => ?_
  rw [avg_comm, avg_set u]
  refine avg_le_const fun e => ?_
  let others (u) := pub (M u) (drawKey (e u))
  calc _ = avg fun x => avg fun M' => F (update others u (pub M' (drawKey x))) := by
        refine avg_congr fun x => avg_congr fun M' => congrArg F (funext fun u' => ?_)
        by_cases replaced : u' = u <;>
          simp only [others, Function.update_apply, replaced, ite_true, ite_false]
    _ ≤ ca * avg fun w => avg fun M' => F (update others u (pub M' w)) :=
      sampler (fun w => avg fun M' => F (update others u (pub M' w)))
        fun _ => avg_nonneg fun _ => F_nonneg _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((avg_comm _).trans_le (uniform others)) bias

/-- A bound of the form of `realKey_le` can be averaged over the ciphertexts. -/
theorem realKey_meanForKeys_le [Finite Θ] [Nonempty Θ] [Finite B] [Nonempty B] {a b : ℚ}
    {g : Θ → (Fin S → Msg P) → (Fin U → KeyMatrix P) → (Fin S → CiphertextMatrix P) → ℚ} {N0 u}
    (each : ∀ θ m encoded f,
      (avg fun A => avg fun e => g θ m (update N0 u (pub A e)) (challengeMatrices dest encoded (update N0 u (pub A e)) f)) ≤
        a * (avg fun N => g θ m (update N0 u N) (challengeMatrices dest encoded (update N0 u N) f)) + b) :
    (avg fun A => avg fun e => meanForKeys dest encoded drawSender g (update N0 u (pub A e))) ≤
      a * (avg fun N => meanForKeys dest encoded drawSender g (update N0 u N)) + b := by
  simp only [meanForKeys, avg_comm (α := Secret P), avg_comm (α := KeyMatrix P)]
  refine (avg_comm _).trans_le (avg_le_mul_avg_add fun θ => ?_)
  refine (avg_comm _).trans_le (avg_le_mul_avg_add fun f => ?_)
  exact (avg_comm _).trans_le (avg_le_mul_avg_add fun m => each θ m _ _)

end

/-- **Hits are rare.** Suppose that the syndromes of a key and those of a ciphertext satisfy square-root
bounds with the losses `Φa` and `Φb`, that decoding is hard at the costs `Wa` and `Wb`, and that the two
samplers have the biases `ca` and `cb`. The attacker makes `n` hash queries, each worth `c` guesses. Then
the probability of a hit has one term for each of the `S` ciphertexts and one for each of the `U` keys.
Her guesses count in full only once for each key.

Here `Q θ` is the test for the remaining random choices `θ`, and `Y θ` counts the queries with each salt.
One query serves at most `μ` challenges. The string `encoded θ s m` is what challenge `s` adds to its
syndromes for the message `m`. The ratios `k`, `ν` and `κ` take the place of three square roots. -/
theorem hit_le_of_rootBounds [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (Q : Θ → HitTest Hard P U S T') {c : ℚ} (c_nonneg : 0 ≤ c) (Y : ∀ θ, SaltCount (Q θ) n μ c)
    (dest : Fin S → Fin U) (encoded : Θ → Fin S → Msg P → Cells P)
    {na ra Wa nb rb Wb Φa Φb Wa_max Wb_max : ℕ} {ca cb ν κ : ℚ} {drawKey : A → Secret P} {drawSender : B → Noise P}
    (keySampler : Scheme.NearlyUniform ca drawKey) (senderSampler : Scheme.NearlyUniform cb drawSender)
    (keyRoot : RootBound ⟨P.k1, 0, P.k2, P.ta, P.la⟩ na ra Φa G Wa_max)
    (senderRoot : RootBound ⟨P.k2, P.la, P.k1, P.tb, P.lb⟩ nb rb Φb G Wb_max)
    (keyHard : Hard Wa na ra P.ta) (senderHard : Hard Wb nb rb P.tb)
    (ranges : (0 < Wa ∧ Wa ≤ Wa_max ∧ 0 < Wb ∧ Wb ≤ Wb_max ∧ 0 < P.k1 ∧ 0 < P.k2) ∧
      0 ≤ ca ∧ 1 ≤ cb ∧ 0 < k ∧ 0 < ν ∧ 0 < κ) :
    (avg fun M : Fin U → _ => avg fun e : Fin U → A => avg fun θ => avg fun f : Fin S → B =>
      avg fun m => (Q θ).hitChance m (fun _ => True) (fun u => pub (M u) (drawKey (e u)))
        (challengeMatrices dest (fun s => encoded θ s (m s)) (fun u => pub (M u) (drawKey (e u))) fun s => drawSender (f s))) ≤
    ca * (
      -- for each ciphertext: the guesses that step 4 may miss, and the loss of step 2
      (1 + k) * (cb * ((1 + ν) *
        ((cb * (1 + κ) - 1 + cb * ((1 + κ⁻¹) * (Φb * (T' + G) / Wb))) * n * (c * ((2 : ℚ) ^ P.lm)⁻¹)) +
        (1 + ν⁻¹) * (Φb * (T' + G) / Wb))) * S +
      -- for each key: all her guesses, and the loss of step 1
      ((1 + k) * (cb * ((1 + ν) * (c * ((2 : ℚ) ^ P.lm)⁻¹)) * (μ * n)) +
        (1 + k⁻¹) * (Φa * (T' + G) / Wa)) * U) := by
  obtain ⟨⟨Wa_pos, Wa_le, Wb_pos, Wb_le, sizes⟩, keyBias, senderBias, k_pos, ν_pos, κ_pos⟩ := ranges
  let hits (watched) := meanForKeys dest encoded drawSender fun θ m => (Q θ).hitChance m watched
  let queries (s) := meanForKeys dest encoded drawSender fun θ _ N ct => ∑ i, (Y θ).carries i s N ct
  have hits_nonneg (watched N) : 0 ≤ hits watched N :=
    avg_nonneg fun θ => avg_nonneg fun _ => avg_nonneg fun _ => (Q θ).nonneg ..
  have queries_nonneg (s N) : 0 ≤ queries s N := avg_nonneg fun θ => avg_nonneg fun _ =>
    avg_nonneg fun _ => Finset.sum_nonneg fun _ _ => ((Y θ).bounded ..).1
  have unionBound {I : Type} [Fintype I] (watched) (part : I → Fin S → Prop) (used : I → Prop)
      (covers : ∀ s, watched s → ∃ i, used i ∧ part i s) (N) :
      hits watched N ≤ ∑ i, ind (used i) * hits (part i) N := by
    simp only [hits, meanForKeys, ← avg_mul, ← avg_sum]
    exact avg_le fun θ => avg_le fun f => avg_le fun m => (Q θ).le_sum _ _ part used covers _ _
  have allQueries (N) : ∑ s, queries s N ≤ μ * n := by
    simp only [queries, meanForKeys, ← avg_sum]
    refine avg_le_const fun θ => avg_le_const fun f => avg_le_const fun m => ?_
    rw [Finset.sum_comm, show μ * n = ∑ _ : Fin n, μ by simp [mul_comm]]
    exact Finset.sum_le_sum fun i _ => (Y θ).total ..
  -- Abbreviate the three terms of the bound.
  generalize hQuery : cb * ((1 + ν) * (c * ((2 : ℚ) ^ P.lm)⁻¹)) = perQuery
  generalize hCiphertext : cb * ((1 + ν) * _ + (1 + ν⁻¹) * _) = perCiphertext
  generalize hKey : (1 + k⁻¹) * (Φa * (T' + G) / Wa) = perKey
  have perQuery_nonneg : 0 ≤ perQuery := by rw [← hQuery]; positivity
  -- Steps 2 to 4, for one challenge under a uniform key.
  have oneChallenge (s N0) : (avg fun N => hits (· = s) (update N0 (dest s) N)) ≤
      perQuery * (avg fun N => queries s (update N0 (dest s) N)) + perCiphertext := by
    rw [avg_meanForKeys, avg_meanForKeys, ← hQuery, ← hCiphertext]
    refine avg_le_mul_avg_add fun θ => avg_le_mul_avg_add fun f => meanIfReal_hit_le dest (encoded θ) drawSender N0 _ s (Y θ)
      c_nonneg senderBias ν_pos κ_pos fun g g_nonneg canRun weight weight_pos => ?_
    refine (senderSampler (fun w => avg fun N => avg fun m => g m (update N0 (dest s) N)
        (challengeMatrices dest (fun s => encoded θ s (m s)) (update N0 (dest s) N) (update (drawSender ∘ f) s w)))
      fun _ => avg_nonneg fun _ => avg_nonneg fun _ => g_nonneg ..).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [avg_comm, avg_congr fun N => avg_comm _, avg_comm]
    exact avg_le_mul_avg_add fun m =>
      realCiphertext_le dest _ (canRun m) senderRoot ⟨Wb_pos, Wb_le⟩ senderHard sizes weight_pos N0 _ s
  -- The union bound over the challenges for that key.
  have uniformKey (u N0) : (avg fun N => hits (dest · = u) (update N0 u N)) ≤
      perQuery * (μ * n) + perCiphertext * ∑ s, ind (dest s = u) := calc
    _ ≤ ∑ s, ind (dest s = u) * avg fun N => hits (· = s) (update N0 u N) := by
      simp only [← avg_mul, ← avg_sum]
      exact avg_le fun N => unionBound _ (fun s => (· = s)) (dest · = u) (fun s own => ⟨s, own, rfl⟩) _
    _ ≤ ∑ s, (perQuery * (avg fun N => queries s (update N0 u N)) +
        perCiphertext * ind (dest s = u)) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rcases eq_or_ne (dest s) u with rfl | other
      · simpa only [ind_pos trivial, one_mul, mul_one] using oneChallenge s N0
      · rw [ind_neg other, zero_mul, mul_zero, add_zero]
        exact mul_nonneg perQuery_nonneg (avg_nonneg fun _ => queries_nonneg ..)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← avg_sum]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (avg_le_const fun N => allQueries _) perQuery_nonneg) le_rfl
  -- Step 1.
  have realKey (u) := sampledKeys_le keySampler keyBias (hits_nonneg (dest · = u)) u fun N0 =>
    (realKey_meanForKeys_le dest encoded drawSender fun θ m encoded f => realKey_le dest encoded ((Q θ).canRun m _) keyRoot
      ⟨Wa_pos, Wa_le⟩ keyHard sizes k_pos N0 u f).trans
      (add_le_add (mul_le_mul_of_nonneg_left (uniformKey u N0) (by positivity)) hKey.le)
  -- The union bound over the keys.
  have challenges : ∑ u, ∑ s, ind (dest s = u) = S := by
    have oneKey (s) : ∑ u, ind (dest s = u) = 1 :=
      (Fintype.sum_eq_single (dest s) fun _ other => ind_neg other.symm).trans (ind_pos rfl)
    rw [Finset.sum_comm]
    simp [oneKey]
  refine (avg_le fun M => avg_le fun e =>
    unionBound _ (fun u => (dest · = u)) (fun _ => True) (fun s _ => ⟨_, trivial, rfl⟩) _).trans ?_
  simp only [avg_sum, ind_pos trivial, one_mul]
  refine (Finset.sum_le_sum fun u _ => realKey u).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, challenges, sum_const_eq_mul_card, Nat.card_fin]
  ring

end ShannonKEM.Basic.Search
