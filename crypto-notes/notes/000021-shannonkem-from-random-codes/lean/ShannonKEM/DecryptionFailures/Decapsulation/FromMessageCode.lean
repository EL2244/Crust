import ShannonKEM.GeneralForm.Failures
import ShannonKEM.ClassicalSecurity.ManyCiphertexts.RealKeys
import ShannonKEM.Specification.Sampler.DistributionOfKey
import ShannonKEM.DecryptionFailures.RandomCoding.IndependentBlocks
import ShannonKEM.Specification.DecoderCircuit.Interface
/-! This file transfers the failure bounds of the message code to the scheme, as bounds on the
probability that the message decoder misses the message (`misses`). Its main result, `ready`,
combines such bounds with a bound on the rejection probability of the overlap test and some
numerical conditions to give what the security proofs need: failure bounds for every key that passes
the test and for the worst of `U` keys, and bounds on how far the sampled secret vectors are from
uniform. -/
noncomputable section
namespace ShannonKEM.Scheme
open Classical Sum Basic Transform Counting
attribute [local irreducible] avg
set_option exponentiation.threshold 1000
variable {D : Slots.MessageCode} {k ta t l lm la lb jg ns kc J : ℕ} {K : OverlapBounds} {δ δ' δ'' ε : ℚ}
theorem bit_at {n i : ℕ} (x : Fin n → Bit) (h : i < n) : bitAt x i = x ⟨i, h⟩ := dite_eq_left h
theorem streams_at (g) {s x : ℕ} (a : s < 2 ^ D.b * (D.n * D.G) + D.n) (b : x < 128) : streams D g s x = flat g ((if s < 2 ^ D.b * (D.n * D.G) then maskAt s else s * 1088) + x) :=
  Slots.flat_at (fun (s : Fin _) (x : Fin 128) => flat g ((if s < 2 ^ D.b * (D.n * D.G) then maskAt s else s * 1088) + x)) ⟨s, a⟩ ⟨x, b⟩
/-- The masks, the tie-breaking values and the multipliers are read from different bits of the
blocks `g` of hash output. -/
theorem unif_masks {n : ℕ} : Unif fun (g : Fin J → Block) (s : Fin J) (x : Fin 128) => flat g ((if s < n then maskAt s else s * 1088) + x) := fun f => by
  rw [← avg_inv (fun (y : Fin J × Fin 128 → Bit) i j => y (i, j)) (fun y p => y p.1 p.2) (fun _ => rfl) (fun _ => rfl) f]
  refine unif_flat (fun p : Fin J × Fin 128 => (if p.1 < n then maskAt p.1 else p.1 * 1088) + p.2) (fun p q h => ?_) (fun p => ?_) fun y => f fun i j => y (i, j)
  · have : p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 := by unfold maskAt at h; split at h <;> split at h <;> (try simp only [Nat.add_assoc] at h) <;> have := digits h (by omega) (by omega) <;> omega
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  · unfold maskAt; split <;> omega
/-- The string of inner block `i` is the start of its own hash block. -/
theorem own_at (g) (i : Fin D.n) {x : ℕ} (b : x < 128) : D.blockStream (streams D g) i x = flat ((parametersOf D k ta t lm kc K).codeBlocks g) (i * 1088 + x) :=
  (streams_at g (Nat.add_lt_add_left i.2 _) b).trans ((congrArg (fun z => flat g (z + x)) (ite_eq_right (by omega))).trans ((Slots.flat_at g ⟨_, Nat.add_lt_add_left i.2 _⟩ ⟨x, by omega⟩).trans
    (Slots.flat_at ((parametersOf D k ta t lm kc K).codeBlocks g) ⟨i, Nat.lt_of_lt_of_eq i.2 (Nat.add_sub_cancel_left ..).symm⟩ ⟨x, by omega⟩).symm))
/-- So the selected slots depend on these blocks alone, and not on the masks. -/
theorem sent_own (g) (μ : Fin lm → Bit) (j : Fin (D.n * D.G)) : D.selectedSlot (fun s x => flat ((parametersOf D k ta t lm kc K).codeBlocks g) ((s - 2 ^ D.b * (D.n * D.G)) * 1088 + x)) μ j = D.selectedSlot (streams D g) μ j := by
  have e (o) (q : o ≤ 64) := (num_inj 32 _ _).2 fun x l => own_at (k := k) (ta := ta) (t := t) (kc := kc) (lm := lm) (K := K) g (rp j).1 (x := o + x) (by omega)
  unfold Slots.MessageCode.selectedSlot Slots.MessageCode.slotNumber
  rw [show j.1 / D.G = (rp j).1 from rfl, e 32 (by decide), e 64 (by decide)]
  simp only [Slots.MessageCode.blockStream, Nat.add_sub_cancel_left]
/-- A candidate is returned if no other message fits the tag. -/
theorem first_sure {l : List (Fin lm → Bit)} {μ} (q : μ ∈ l) : firstFit l (· = μ) = μ := by
  unfold firstFit
  cases e : l.find? fun ν => @decide (ν = μ) (propDecidable _) with
  | none => simpa using List.find?_eq_none.1 e μ q
  | some ν => simpa using List.find?_some e
/-- Any choice of slots and candidates extends to a `Coding`. -/
theorem opened' (R : Parameters) : R.Open := fun slot list =>
  let L (R' : Parameters) : Table (Fin R'.slots) (Fin R'.la) → (Fin R'.maskBlocks → Block) → Table (Fin R'.lb) (Fin R'.la) → List (Fin R'.lm → Bit) := if h : R = R' then h ▸ list else fun _ _ _ => []
  have e : L R = list := dite_eq_left rfl
  ⟨⟨fun R' => if h : R = R' then h ▸ slot else fun _ _ _ => 0, L, fun R' T g y => firstFit (L R' T g y), fun _ _ _ _ _ => first_sure⟩, dite_eq_left rfl, e, fun T g y => congrArg (fun l => firstFit (l T g y)) e⟩
/-- The bits of the 100 draws for a key. Each draw starts on a new block. -/
def tries (x : Fin J → Block) : Slots.Samples l t := fun i p => flat x (1088 * blocksFor l t * i + p)
/-- The vectors sampled from a stream depend only on its first `64 l t` bits. -/
theorem vecs_at (h8 : 8 ≤ t) {x y : ℕ → Bit} (e : ∀ p, p < 64 * (l * t) → y p = x p) : (fun w : Fin l => vectorOfRanks (Slots.rank (k + k) t fun p => y (64 * (w * t) + p)) t) = Slots.sampleVectors k l t fun p => x p :=
  funext fun w => pick_congr t fun j q => Slots.rank_congr fun c h => by
    have a := Slots.reads h8 h
    have b := Nat.mul_le_mul_right t (Nat.succ_le_of_lt w.2)
    have o : 64 * (w * t) + (512 * Slots.groupOf t j + c) < 64 * (l * t) := by rw [Nat.succ_mul] at b; omega
    exact (e _ o).trans (bit_at (fun p : Fin (64 * (l * t)) => x p) o).symm
/-- The vectors of a key are those that the failure bound of the message code speaks of. -/
theorem key_eq (h8 : 8 ≤ ta) (x : Fin J → Block) : (squareParameters k ta t la lb lm jg ns kc K).keyVectors x = Slots.sampleKey k K (tries (l := la) (t := ta) x) :=
  congrArg (firstPassing _) (funext fun i : Fin 100 => let y p := flat x (1088 * blocksFor la ta * i + p); vecs_at h8 (x := y) (y := y) fun _ _ => rfl)
/-- So are the sender's vectors. -/
theorem vecs_eq (h8 : 8 ≤ t) {x y : Fin J → Block} (e : ∀ p, p < 64 * (lb * t) → flat y p = flat x p) : (squareParameters k ta t la lb lm jg ns kc K).senderVectors y = Slots.sampleVectors k lb t fun p => flat x p := vecs_at h8 e
/-- Uniform blocks give uniform bits for the sender's vectors. -/
theorem unif_tape8 : Unif fun (x : Fin (l * t / 17 + 1) → Block) (p : Fin (64 * (l * t))) => flat x p := unif_flat (fun i : Fin (64 * (l * t)) => i.1) (fun _ _ => Fin.ext) fun i => by omega
/-- Uniform blocks give independent uniform bits for the 100 draws. -/
theorem unif_tries : Unif (tries (J := (99 + 1) * blocksFor l t) (l := l) (t := t)) := fun f => by
  have s : 64 * (l * t) ≤ 1088 * blocksFor l t := by unfold blocksFor; omega
  rw [← avg_inv (fun (y : Fin 100 × Fin (64 * (l * t)) → Bit) i j => y (i, j)) (fun y p => y p.1 p.2) (fun _ => rfl) (fun _ => rfl) f]
  refine unif_flat (fun p : Fin 100 × Fin (64 * (l * t)) => 1088 * blocksFor l t * p.1 + p.2) (fun p q h => ?_) (fun p => ?_) fun y => f fun i j => y (i, j)
  · rw [Nat.mul_comm _ p.1.1, Nat.mul_comm _ q.1.1] at h
    have := digits h (by omega) (by omega)
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  · have := Nat.mul_le_mul_left (1088 * blocksFor l t) (Nat.le_of_lt_succ p.1.2)
    omega
variable [C : Coding]
/-- The matrix cancels: `strip` leaves the entry of the decoding table for the selected slot, its
mask, and the noise bit. -/
theorem strip_eq (R : Parameters) (sk : R.encryption.Sk) (A g c μ j i) {n} (q : C.slot R (R.codeBlocks g) μ j = n) : R.strip sk (R.encryption.encrypt A (R.encryption.publicKey A sk) g c μ ∘ inl) j i = (R.slotString A n (inr i) + (fun r => R.slotString A n (inl r)) ⬝ᵥ (R.keyVectors sk i ∘ inr)) + flat g (maskAt n + i) +
    (((R.keyVectors sk i ∘ inl) ⬝ᵥ (R.senderVectors c j ∘ inr)) + (R.senderVectors c j ∘ inl) ⬝ᵥ (R.keyVectors sk i ∘ inr)) := by
  subst q
  have e (v w) : (fun c => (fun r => R.A A r c) ⬝ᵥ v) ⬝ᵥ w = (fun a => R.A A a ⬝ᵥ w) ⬝ᵥ v := (congrArg (· ⬝ᵥ w) (funext fun _ => dotProduct_comm ..)).trans ((dot_swap v (R.A A) w).trans (dotProduct_comm ..))
  show 0 + (_ + _) + ((fun c => R.keyVectors sk i (inl c) + (fun r => R.A A r c) ⬝ᵥ _) ⬝ᵥ _) + (fun r => _ + (_ + 0) + R.A A r ⬝ᵥ _) ⬝ᵥ _ = _
  simp only [add_zero]
  rw [dot_add, dot_add, dot_add]
  exact (by decide : ∀ a b c d x e f : Bit, d = x → 0 + (a + b) + (c + d) + (e + f + x) = a + f + b + (c + e)) _ _ _ _ _ _ _ (e ..)
omit C in
/-- The number of a selected slot is in range. -/
theorem sent_lt (W) (μ : Fin lm → Bit) (j : Fin (D.n * D.G)) : D.selectedSlot W μ j < 2 ^ D.b * (D.n * D.G) := Slots.slot_lt (rp j).1 (rp j).2 _
attribute [local irreducible] Slots.MessageCode.Decodable Slots.MessageCode.selectedSlot Slots.sampleKey Slots.sampleVectors Slots.PassesOverlapTest Parameters.senderVectors Parameters.keyVectors
/-- An admissible decoder misses the message only if it is not decodable. So the failure bounds of the
message code hold for the scheme. -/
theorem misses (hl : D.l ≤ 128 ∧ 8 ≤ ta ∧ 8 ≤ t) (u : Admissible D k ta t lm kc K C) (e : D.FailureBounds k ta t lm K δ δ' δ'' ε) : (parametersOf D k ta t lm kc K).MissBounds δ δ' δ'' ε := by
  obtain ⟨d, a, b, e, e', -⟩ := e
  obtain ⟨u, w⟩ := u
  refine ⟨fun sk => d (tries sk), fun sk A μ => Rat.le_trans ?_ (a _ (tableLines ((parametersOf D k ta t lm kc K).decodingTable sk A)) μ), Rat.le_trans (le_of_eq (unif_tries d)) b, fun sk q => e _ (Eq.mp (congrArg (Slots.PassesOverlapTest K) (key_eq hl.2.1 sk)) q),
    Rat.le_trans (le_of_eq (unif_tries fun y => ind (δ'' < d y))) e'⟩
  · refine Rat.le_trans (avg_le fun g => ?_) (le_of_eq (unif_masks (n := 2 ^ D.b * (D.n * D.G)) _))
    refine Rat.le_trans ?_ (le_of_eq (unif_tape8 _))
    refine avg_le fun x => ind_le fun q s => q ?_
    refine w _ _ _ _ (Eq.mp (congrArg (fun y : Table (Fin (D.n * D.G)) (Fin D.l) => D.Decodable _ _ (flat y) μ) (funext fun j => funext fun i => Eq.trans ?_ (strip_eq (parametersOf D k ta t lm kc K) sk A g x μ j i (u g μ j)).symm)) s)
    have z {e e' : Table (Fin D.l) (Fin k ⊕ Fin k)} {f f' : Table (Fin (D.n * D.G)) (Fin k ⊕ Fin k)} (p : e' = e) (q : f' = f) :
      ((e i ∘ inl) ⬝ᵥ (f j ∘ inr)) + (f j ∘ inl) ⬝ᵥ (e i ∘ inr) = ((e' i ∘ inl) ⬝ᵥ (f' j ∘ inr)) + (f' j ∘ inl) ⬝ᵥ (e' i ∘ inr) := by rw [p, q]
    have a := sent_lt (streams D g) μ j
    exact congr (congrArg _ (congr (congrArg _ (Slots.flat_at ((parametersOf D k ta t lm kc K).decodingTable sk A) ⟨_, a⟩ i)) ((streams_at g (Nat.lt_add_right _ a) (by omega)).trans (congrArg (fun z => flat g (z + i)) (ite_eq_left a)))))
      (z (e' := (parametersOf D k ta t lm kc K).keyVectors sk) (f' := (parametersOf D k ta t lm kc K).senderVectors x) (key_eq hl.2.1 sk) (vecs_eq hl.2.2 fun _ _ => rfl))
/-- Decryption fails only if the message is not among the decoder's candidates. -/
theorem fail_le {R : Parameters} (sk A μ) : R.encryption.withLongTag.failureProb sk A μ ≤ R.missProb sk A μ :=
  Rat.le_trans (le_of_eq (failureProb_withLongTag R.encryption sk A μ)) (avg_le fun g => avg_le fun c => ind_le fun q v => q (Coding.sure _ _ _ _ _ v))
/-- So each key has a bound on its failure probability, and the mean of these bounds is at most `δ`. -/
theorem Parameters.MissBounds.mean {R : Parameters} (m : R.MissBounds δ δ' δ'' ε) : ∃ d : R.encryption.Sk → ℚ, (∀ sk A μ, R.encryption.withLongTag.failureProb sk A μ ≤ d sk) ∧ avg d ≤ δ :=
  m.imp fun _ q => ⟨fun sk A μ => Rat.le_trans (fail_le ..) (q.1 sk A μ), q.2.1⟩
/-- What the security proof needs: the failure bounds for every key that passes the overlap test and
for the worst of `U` keys, and the densities of the recipient's and the sender's vectors. -/
theorem ready {s c : ℚ} (m : (squareParameters k ta t la lb lm jg ns kc K).MissBounds δ δ' δ'' ε) (dr : Slots.RejectionBound (k + k) la ta K s)
    (ok : ((0 ≤ δ' ∧ 0 ≤ δ'') ∧ (8 ≤ ta ∧ ta ≤ k + k) ∧ 8 ≤ t) ∧ t ≤ k + k ∧ (la * ta * (k + k) * 268435457 ≤ 2 ^ 64 ∧ s ≤ 1 / 21) ∧ lb * t * (k + k) * 268435457 ≤ 2 ^ 64)
    (hc : 0 ≤ s ∧ 268435457 / 268435456 ≤ c ∧ 268435457 / 268435456 + 268435457 / 268435456 * s * c ≤ c) : let R := squareParameters k ta t la lb lm jg ns kc K
    R.EveryKeyFailure δ' ∧ FailuresAndSampling R (fun U => min (U * δ) (min (δ'' + U * (ε * δ' + 1 / 2 ^ 384)) (δ' + U / 2 ^ 384))) c (1 + 1 / 2 ^ 100) := by
  intro R
  obtain ⟨d, a, mn, e, e'⟩ := m
  obtain ⟨⟨p, ha, h8⟩, ok⟩ := ok
  obtain ⟨W, ek, dom, bad⟩ := Slots.keyed dr ha.1 ⟨ha.2, ok.2.1⟩ hc
  let wb (x : Fin R.encryption.coinBlocks → Block) : Noise R.shape := Slots.words8 (l := lb) ok.1 fun p => flat x p
  have u (f : Noise R.shape → ℚ) : (avg fun x => f (wb x)) = avg fun x => f (Slots.words8 (l := lb) ok.1 x) := unif_tape8 fun y => f (Slots.words8 (l := lb) ok.1 y)
  have db : NearlyUniform (1 + 1 / 2 ^ 100) wb := fun f q => Rat.le_trans (le_of_eq (u f)) (Slots.vecs8_dom100 h8 ok.1 ok.2.2 f q)
  have eb : SamplesSender R wb := ⟨fun y x => vecs_eq h8 fun _ => flat_withFillByte R y x, fun f q => by
    have z {a b : ℚ} (x : 268435456 / 268435457 * a ≤ b) (y : 0 ≤ a) : a ≤ 1001 / 1000 * b := by keep x y; lin
    exact z (Rat.le_trans (Slots.vecs8_low28 h8 ok.1 ok.2.2 f q) (le_of_eq (u f).symm)) (avg_nonneg q)⟩
  have w : VectorsNearlyUniform R c (1 + 1 / 2 ^ 100) := ⟨fun x => W (tries x), wb, fun x => (key_eq ha.1 x).trans (ek _), eb, fun f q => Rat.le_trans (le_of_eq (unif_tries fun y => f (W y))) (dom f q), db⟩
  have l (sk A μ) := Rat.le_trans (fail_le sk A μ) (a sk A μ)
  have every : R.EveryKeyFailure δ' := fun sk q A μ => Rat.le_trans (l sk A μ) (e sk q)
  have z (sk : R.encryption.Sk) : ind (¬ Slots.PassesOverlapTest K (R.keyVectors sk)) = ind (¬ Slots.PassesOverlapTest K fun i => (W (tries sk) i).1) := congrArg (fun e => ind (¬ Slots.PassesOverlapTest K e)) ((key_eq ha.1 sk).trans (ek _))
  exact ⟨every, fun U => (Slots.worst (f := fun sk (i : _ × _) => R.encryption.withLongTag.failureProb sk i.1 i.2) (fun sk i => ⟨avg_le_const fun _ => avg_le_const fun _ => ind_le_one _, l sk i.1 i.2⟩)
    (fun sk => Rat.le_trans (avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _) (l sk (fun _ _ => 0) fun _ => 0)) mn e e'
    (Rat.le_trans (le_of_eq ((avg_congr z).trans (unif_tries fun y => ind (¬ Slots.PassesOverlapTest K fun i => (W y i).1)))) bad) p U).imp fun D q => ⟨q.1, fun sk u A μ => q.2.1 sk u (A, μ),
      by dsimp only; rw [show (U : ℚ) / 2 ^ 384 = U * (1 / 2 ^ 384) by rw [Rat.div_def, Rat.div_def, Rat.one_mul]]; exact q.2.2⟩, w⟩
end ShannonKEM.Scheme
