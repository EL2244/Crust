import Vrf.Lattice.Witness.Pins
import Vrf.Lattice.Main
/-! # Pins: the wrappers of the algorithms, what the prover shows, the edges that no test vector reaches, and the figures of Lemmas 7
and 8 and of the streams -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Vrf.Core Claims.Step6 Lattice.Streams Leftover
open scoped ENNReal

/-- The scheme, its verifier and its users run the four algorithms, add nothing and pass on all that they return. With no corruption,
only a request for a proof opens an input. -/
def Wrappers : Prop := ∀ (P : Params) rule, let S := scheme P rule
  (S.keygen = keygen P ∧ S.toVerifier.verify = verify P ∧ (∀ pk k x, S.eval pk k x = some <$> evaluate P k x) ∧
    ∀ pk k x rnd, S.prove pk k x rnd = (·, k) <$> prove rule k x rnd) ∧
  keygen P = sample (unif Seed) >>= (fun seed => (fun k => (k.pk, k)) <$> expandSeed P seed) ∧ rom P = .random (fun _ => unif P.Stream) ∧
  (∀ (U : S.Users) pk k i x rnd, (S.system U).output pk (i, x) k = some <$> evaluate P (k i).1 x ∧
    (·.1) <$> (S.system U).act pk (.prove i x rnd) k = prove rule (k i).2 x rnd ∧
    (S.system U).act pk (.corrupt i) k = pure (if U.corrupt then some (k i).2 else none, k)) ∧
  (∀ n, let all := S.system (crowd P rule n); (∀ pk i k, all.act pk (.corrupt i) k = pure (none, k)) ∧
    ∀ l e, (∀ i, (.corrupt i, true) ∉ l) → (all.opens l e ↔ ∃ a, (.prove e.1 e.2 a, true) ∈ l)) ∧
  user P rule = S.system (crowd P rule 1)
/-- A key holds its seed and the repeats of its own stream, the simulator draws repeats by their law, and these are independent of the
secrets. The secret s_0 of every key has its weight. -/
def KeyShows : Prop := (∀ (P : Params) (g : Bytes → P.Stream) seed, ∀ k ∈ (fixed g (expandSeed P seed)).support,
    k.seed = seed ∧ k.repeats = Secrets.repeats P (g (xofIn P 1 (List.ofFn seed)))) ∧
  (∀ P, repeatsLaw P = (unif P.Stream).map (Secrets.repeats P)) ∧ ∀ P ∈ [cat1, cat3, cat5, tight],
    Near (Secrets.draw P) (Secrets.repeats P) (idealSecrets P) (256 * P.n0 / 2 ^ 191 + 2⁻¹ ^ 3000) ∧
    ∀ (g : Bytes → P.Stream) seed, ∀ k ∈ (fixed g (expandSeed P seed)).support, k.S.s0.inner k.S.s0 = P.weight
/-- Every verdict is shown as it is, and every state that passes the guard is shown, with a body or without. -/
def VerdictsShown : Prop := ∀ (P : Params) rule (k : SecretKey P) x rnd,
  (∀ g claim, let b := inputVec P (g (hashIn P k.pk x 0 [])); claimOf P (dot P b k.S.k) = some claim →
    fixed g ((·.2.2.2) <$> prove rule k x rnd) = fixed g ((·.2) <$> untilBody (attempt rule k x rnd b claim) (List.range 4096))) ∧
  (∀ (f : ℕ → Hashing P (Verdict P)) a l v, f a = pure v → v.body = none →
    untilBody f (a :: l) = (fun r => (r.1, v :: r.2)) <$> untilBody f l) ∧
  ∀ K K7 b claim (y : State P), judge K K7 b claim none = .walk ∧ (¬ Bounded y → judge K K7 b claim (some y) = .bound) ∧
    (Bounded y → ¬ Guard y K K7 b claim → judge K K7 b claim (some y) = .guard) ∧
    (Bounded y → Guard y K K7 b claim → judge K K7 b claim (some y) = .passed y (encode P.tables K y.1 y.2.1 y.2.2.1 y.2.2.2))
/-- Step 1 of Verify reads each layer to its last coefficient. -/
def KeyChecks : Prop := ∀ P pk, KeyOk P pk ↔ pk.length = P.offset 7 ∧ (∀ n < 256 * (P.L1.ℓ * P.n1), readT P pk 0 n < P.L1.q) ∧
  (∀ n < 256 * (P.L2.ℓ * P.n2), readT P pk 1 n < P.L2.q) ∧ (∀ i ∈ [2, 3, 4], ∀ n < 256 * (4 * P.n2), readT P pk i n < P.q) ∧
  (∀ n < 256 * (P.r6 * P.n6), readT P pk 5 n < P.q) ∧ ∀ n < 256 * P.bind, readT P pk 6 n < P.q
/-- The bounds 8 and Z are allowed, an input may have 2^64 - 1 bytes, and a draw past the end is 0. -/
def Edges : Prop :=
  (∀ (P : Params) (y : State P), Bounded y ↔ (∀ j, y.1 j ∈ Set.Icc (-8) 8) ∧ ∀ i k, y.2.1 i k ∈ Set.Icc (-P.Z : ℤ) P.Z) ∧
  (∀ n < 2 ^ 64, ∃ x : Input, x.1.length = n) ∧ ∀ L (s : Stream L) start M i, (tries s start M).length ≤ i → uniform s start M i = 0
/-- α is 1.190259… or 1.249151…, the tags have the page's figures, and so have the phases and the streams. -/
def ModelFigures : Prop := (∀ P ∈ [cat1, tight], 1.190259 ^ 2 < P.a ∧ P.a < 1.19026 ^ 2) ∧
  (∀ P ∈ [cat3, cat5], 1.249151 ^ 2 < P.a ∧ P.a < 1.249152 ^ 2) ∧
  Each (fun P (e : ℕ × ℕ) => ∀ S, let keys : PMF _ := do pure (Head.make (← sharedLaw P) S, Binding.make (← bindingLaw P) S)
    mean keys (fun k => heaviest k.1 k.2) ≤ 2⁻¹ ^ e.1 ∧ mass keys {k | 2⁻¹ ^ e.2 < heaviest k.1 k.2} ≤ 2⁻¹ ^ 170)
    (510, 425) (765, 680) (1020, 935) (510, 425) ∧
  (Smooth cat1 400 ∧ Smooth cat3 637 ∧ Smooth cat5 856 ∧ Smooth tight 398) ∧
  ∀ P ∈ [cat1, cat3, cat5, tight], ∀ u ∈ uses P,
    (unif P.Stream).toOuterMeasure {s | ((tries s u.1 u.2.1).filter (· < u.2.1)).length < u.2.2} ≤ 2⁻¹ ^ 3000
/-- The uses of Uniform(M), with their counts. -/
def UseCounts : Prop := [cat1, cat3, cat5, tight].map (fun P => (uses P).map fun u => (u.1, bits u.2.1, u.2.2 / 256)) = [
  [(0, 15, 72), (0, 20, 144), (0, 48, 324), (0, 48, 648), (0, 48, 288), (0, 200, 36), (18432, 8, 324)],
  [(0, 14, 144), (0, 22, 336), (0, 52, 784), (0, 52, 2688), (0, 52, 480), (0, 256, 48), (24576, 8, 572)],
  [(0, 16, 336), (0, 23, 544), (0, 52, 1156), (0, 52, 4284), (0, 52, 819), (0, 328, 63), (36864, 8, 732)],
  [(0, 15, 72), (0, 20, 144), (0, 48, 324), (0, 48, 792), (0, 48, 352), (0, 224, 44), (18432, 8, 348)]]
/-- `Blurred` takes every weight up to 1, its subgroups are the multiples of 4 and of 2, and a constant phase is not blurred. -/
def Blurs : Prop := (∀ (n q : ℕ) (a : ZMod q), a ∈ multiples n (ZMod q) ↔ ∃ b, n * b = a) ∧
  ∀ (P : Params) (q : ℕ) [NeZero q] (H : AddSubgroup (ZMod q)) e c others, (∀ side : State P → Unit, ∀ f, Blurred H e c others side f →
    mean (drawnLaw P) (fun u => lumps H (withC P c) 1 side (f u)) ≤ 2⁻¹ ^ e) ∧
  (H ≠ ⊥ → ¬ Blurred H (e + 2) c others (fun _ => ()) fun _ _ => 0)
def ShownPins : Prop := KeyShows ∧ VerdictsShown
def EdgePins : Prop := KeyChecks ∧ Edges ∧ UseCounts
def FigurePins : Prop := ModelFigures ∧ Blurs

theorem wrappers : Wrappers := fun P rule => by
  refine ⟨⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl, rfl, fun _ _ _ _ _ _ => ⟨rfl, ?_, rfl⟩,
    fun n => ⟨fun _ _ _ => rfl, fun l e c => ⟨?_, fun ⟨a, m⟩ => .inr ⟨_, a, m, .inl rfl⟩⟩⟩, rfl⟩
  · simp only [Functor.map_map]; exact id_map _
  · rintro (⟨l', s, -⟩ | ⟨x, a, m, rfl | f⟩)
    exacts [absurd (s.subset (.head _)) (c _), ⟨a, m⟩, f.elim]
theorem keyShows : KeyShows := by
  have key {P : Params} {g : Bytes → P.Stream} {seed k} (m : k ∈ (fixed g (expandSeed P seed)).support) : k = keyAt g seed :=
    (PMF.mem_support_pure_iff ..).1 m
  refine ⟨fun P g seed k m => key m ▸ ⟨rfl, rfl⟩, fun _ => rfl, fun P h => ⟨draws.2.2.1 P (draws.1.1 P h), fun g seed k m => ?_⟩⟩
  exact key m ▸ Gaps.inner_draw (draws.1.1 P h).2.2.1 _
theorem verdictsShown : VerdictsShown := fun P rule k x rnd => by
  refine ⟨fun g claim => ?_, fun f a l v e n => ?_, fun K K7 b claim y => ⟨rfl, fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩⟩
  · intro b e
    unfold prove
    generalize List.range 4096 = l
    show fixed g (_ <$> (match claimOf P (dot P b k.S.k) with | none => _ | some c => _)) = _
    rw [e]; simp only [Prog.bind_eq, Prog.map_eq, Prog.bind_assoc]; rfl
  · rw [untilBody, e]; exact if_neg (by simp [n])
  all_goals simp [judge, *]
theorem keyChecks : KeyChecks := fun P pk => by
  refine and_congr_right fun _ => ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), fun i m => ?_, h 5 (by decide), h 6 (by decide)⟩,
    fun ⟨a, b, c, d, e⟩ i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  · interval_cases i
    exacts [a, b, c 2 (by decide), c 3 (by decide), c 4 (by decide), d, e]
theorem edges : Edges := by
  refine ⟨fun P y => by simp only [Bounded, abs_le, Set.mem_Icc], fun n h => ⟨⟨.replicate n 0, by simpa using h⟩, by simp⟩,
    fun L s start M i h => ?_⟩
  rw [uniform, List.getD_eq_default _ _ ((List.length_filter_le ..).trans h)]; rfl
theorem modelFigures : ModelFigures := by
  refine ⟨?_, ?_, ⟨lemma7.1.2, lemma7.2.1.2, lemma7.2.2.1.2, lemma7.2.2.2.2⟩, lemma8, fun P h => draws.1.2 P (draws.1.1 P h)⟩ <;>
    simp only [List.forall_mem_cons, Params.a, tight, cat1, cat3, cat5] <;> norm_num
theorem useCounts : UseCounts := by unfold UseCounts; decide +kernel
theorem blurs : Blurs := by
  refine ⟨fun n q a => by simp [multiples], fun P q _ H e c o => ⟨fun _ _ h => h 1 fun _ _ => le_rfl, fun n h => ?_⟩⟩
  have h : lumps H (withC P c) 1 (fun _ => ()) (fun _ => (0 : ZMod q)) ≤ _ := (mean_const _ _).ge.trans (h (fun _ => 1) fun _ _ => le_rfl)
  simp only [lumps, l1] at h
  have t := (ENNReal.le_tsum ((), (0 : ZMod q))).trans h
  have : Nontrivial H := (AddSubgroup.nontrivial_iff_ne_bot H).2 n
  have b : blur H (Leftover.law (withC P c) 1 fun _ => ((), (0 : ZMod q))) ((), 0) ≤ 2⁻¹ := by
    have two : (2 : ℝ≥0∞) ≤ Fintype.card H := by exact_mod_cast Fintype.one_lt_card
    simp only [blur, Leftover.law, Pi.one_apply, one_mul, mean_const, zero_add]
    refine le_trans (le_of_eq ?_) (ENNReal.inv_le_inv.2 two)
    simp only [mean]
    rw [tsum_eq_single 0 fun k hk => by simp [ind, eq_comm (a := (0 : ZMod q)), hk]]
    simp [ind, unif]
  have a : Leftover.law (withC P c) 1 (fun _ => ((), (0 : ZMod q))) ((), 0) = 1 := by simp [Leftover.law, mean_const, ind]
  have : (2⁻¹ : ℝ≥0∞) ≤ 2⁻¹ ^ (e + 2) := by
    refine le_trans ?_ (le_self_add.trans t)
    rw [a]; exact ENNReal.one_sub_inv_two.ge.trans (tsub_le_tsub_left b 1)
  have lt : (2⁻¹ : ℝ≥0∞) ^ (e + 2) < 2⁻¹ := by
    calc _ ≤ (2⁻¹ : ℝ≥0∞) ^ 2 := pow_le_pow_of_le_one (by simp) (by simp) (by omega)
      _ < _ := by rw [sq]; exact (ENNReal.mul_lt_mul_left (by simp) (by simp) (by simp : (2⁻¹ : ℝ≥0∞) < 1)).trans_eq (by simp)
  exact lt.not_ge this
theorem shownPins : ShownPins := ⟨keyShows, verdictsShown⟩
theorem edgePins : EdgePins := ⟨keyChecks, edges, useCounts⟩
theorem figurePins : FigurePins := ⟨modelFigures, blurs⟩
end Vrf.Lattice.Witness
