import PerfectCorrectness.Oracle.Candidates
import Shared.Cryptography.ExtraGates.Indist

/-!
# An oracle that hides nothing has no perfect primitives (Theorem 5.1(b))

In each primitive, a secret bit is determined by what the attacker sees: the bit of a commitment, the plaintext of a scheme
that never fails, the key of such a protocol, or a bit of the input of an injective function. So a small circuit finds it.
The attack is never wrong, and for this reason it applies to each primitive directly, with no need to build a commitment
first.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Filter Oracle

variable {O : Oracle} {σ : Type} [Coded σ] {shape : ℕ → σ} {Y : ℕ → Type} [∀ n, Coded (Y n)]

/-- Data whose dimensions are computed with the oracle are short. -/
theorem bounded_of_computes (h : O.Computes enc shape) (short : Bounded (fun n => enc (shape n)) Y) : Bounded enc Y :=
  let ⟨b, poly, le⟩ := short; ⟨b, poly.pull_of_size id (OTime.size h), le⟩

theorem never_of_ex_pr_nonpos {A B : Type} {μ : Law A} {ν : A → Law B} {E : A → B → Prop}
    (h : (μ.ex fun a => (ν a).pr (E a)) ≤ 0) {a b} (ha : a ∈ μ.support) (hb : b ∈ (ν a).support) : ¬E a b :=
  Law.pr_eq_zero_iff.1 ((μ.ex_eq_zero_iff fun _ => Law.pr_nonneg ..).1
    (h.antisymm (μ.ex_nonneg _ fun _ => Law.pr_nonneg ..)) a ha) b hb

theorem eventually_resists {P : ℕ → ℕ → ℝ → Prop} (secure : Polynomially P) {k : ℕ → ℕ} (poly : PTime enc k) :
    ∀ᶠ n in atTop, ∃ S ≥ k n, ∃ ε < 1 / 2, P n S ε := by
  obtain ⟨a, large⟩ := (eventually_le_pow (poly.pbound.add (.const 3))).exists
  filter_upwards [large, secure a] with n large secure
  exact ⟨_, by omega, _, one_div_lt_one_div_of_lt two_pos (by exact_mod_cast (by omega : 2 < n ^ a)), secure⟩

variable [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))]

/-- A game turns a tape of any length into a view and a secret bit, in polynomial time with the oracle. -/
structure IsGame (O : Oracle) (play : ∀ n N, Tape N → Y n × F2) : Prop where
  computes : ∀ {γ : Type} {e : γ → Tree} {n N : γ → ℕ} {r : ∀ c, Tape (N c)},
    O.Computes e n → PTime e r → O.Computes e fun c => play (n c) (N c) (r c)

/-- If the view determines the secret, then a circuit of polynomial size finds it, for infinitely many `n`. -/
theorem HidesNothing.exists_circuit (h : HidesNothing O) {play : ∀ n N, Tape N → Y n × F2} (game : IsGame O play)
    (dimensions : O.Computes enc shape) (bits : ∀ e, PTime e shape → PSpace e Y ∧ Bounded e Y)
    (determined : ∀ᶠ n in atTop, ∀ N, Function.FactorsThrough (fun r => (play n N r).2) fun r => (play n N r).1) :
    ∀ᶠ a in atTop, ∃ c, ∃ᶠ n in atTop,
      ∃ D, HasCircWith O.gates D (n ^ c) ∧ ∀ r, D (play n (n ^ a) r).1 = (play n _ r).2 := by
  refine (eventually_forall_le_pow (k := fun p => (enc p.2).size) PTime.var.size
    (bounded_of_computes dimensions (bits _ PTree.self).2)).mono fun a short => ?_
  -- The message of the candidate is the code of the view, which a small circuit can write down.
  obtain ⟨c, often⟩ := h a (fun p => (encode (play p.1 _ p.2).1, (play p.1 _ p.2).2)) <| OTime.polyTimeWith <|
    (game.computes (e := ext enc fun n => Tape (n ^ a)) (n := Sigma.fst) (.of_ptime PTree.self.fst) PTime.var).post
      fun _ h => h.fst.encode.pair h.snd
  have hn : PTime (fun n => enc (n, shape n)) fun n => n := PTree.self.fst
  have hshape : PTime (fun n => enc (n, shape n)) shape := PTree.self.snd
  obtain ⟨size, poly, write⟩ := PTime.hasCirc (e := fun n => enc (n, shape n))
    (f := fun n (y : Y n) => firstBits (n ^ a) (encode y)) (by unfold firstBits; ptime) (bits _ hshape).1 (by ptime)
  obtain ⟨d, small⟩ := (eventually_le_pow ((show PTime enc fun n : ℕ => n ^ c by ptime).pbound.add
    (poly.pull_of_size id (OTime.size ((Computes.of_ptime .self).pair dimensions))))).exists
  refine ⟨d, (often.and_eventually (determined.and (short.and small))).mono fun n ⟨attack, determined, short, small⟩ => ?_⟩
  have faithful {y y' : Y n} (same : firstBits (n ^ a) (encode y) = firstBits (n ^ a) (encode y')) : y = y' := by
    have begins (y : Y n) : encode y <+: word (firstBits (n ^ a) (encode y)) :=
      List.prefix_iff_eq_take.2 (word_firstBits ((codeLength_eq y).trans_le (short y))).symm
    obtain ⟨_, hy⟩ := begins y
    obtain ⟨_, hy'⟩ := begins y'
    exact enc_injective (Tree.word_append_inj (hy.trans (same ▸ hy'.symm))).1
  obtain ⟨D, circuit, reads⟩ := attack fun r r' same => determined _ (faithful same)
  exact ⟨_, (circuit.comp (write n).with).mono small, reads⟩

/-- Two distributions with disjoint supports, both of which a game can reach, are told apart. -/
theorem HidesNothing.not_hides (h : HidesNothing O) {view : ∀ n N, Tape N → Y n}
    (game : IsGame O fun n N r => (view n N r, r.1))
    (dimensions : O.Computes enc shape) (bits : ∀ e, PTime e shape → PSpace e Y ∧ Bounded e Y)
    {μ : ∀ n, F2 → Law (Y n)} (possible : ∀ n N r, view n N r ∈ (μ n r.1).support)
    (reached : ∀ᶠ a in atTop, ∀ᶠ n in atTop, ∀ x, ∀ y ∈ (μ n x).support, ∃ r, view n (n ^ a) (x, r) = y)
    (disjoint : ∀ᶠ n in atTop, ∀ x x', ∀ y ∈ (μ n x).support, y ∈ (μ n x').support → x = x') :
    ¬Polynomially fun n S ε => IndistWith O.gates S ε (μ n 0) (μ n 1) := fun secure => by
  have determined : ∀ᶠ n in atTop, ∀ N, Function.FactorsThrough Prod.fst (view n N) :=
    disjoint.mono fun n disjoint N r r' same => disjoint _ _ _ (possible n N r) (by rw [same]; exact possible n N r')
  obtain ⟨a, ⟨c, often⟩, reached⟩ := ((h.exists_circuit game dimensions bits determined).and reached).exists
  obtain ⟨n, ⟨D, circuit, reads⟩, reached, S, large, ε, small, secure⟩ :=
    (often.and_eventually (reached.and (eventually_resists secure (k := fun n => n ^ c) (by ptime)))).exists
  have right (x y) (hy : y ∈ (μ n x).support) : D y = x := let ⟨r, hr⟩ := reached x y hy; hr ▸ reads (x, r)
  have advantage := secure D (circuit.mono large)
  rw [Law.pr_eq_zero_iff.2 fun y hy => by simp [right 0 y hy], Law.pr_eq_one_iff.2 (right 1)] at advantage
  linarith [(abs_le.1 advantage).1]

/-- A binding commitment determines its bit. -/
theorem HidesNothing.no_commitment (h : HidesNothing O) : ¬O.HasCommitment := by
  rintro ⟨k, m, commit, coins, efficient, binding, hiding'⟩
  have game : IsGame O fun n _ r => (commit n r.1 (resize _ _ r.2.1), r.1) := .mk fun hn hr =>
    (Oracle.Efficient.call efficient hn ((Computes.of_ptime hr.fst).pair ((hn.call coins).resize hr.snd.fst))).pair
      (.of_ptime hr.fst)
  have length : O.Computes enc m :=
    (game.computes (.of_ptime .self) (.const (0 : Tape 0))).post fun _ h => ptime_length h.fst
  refine h.not_hides game length (fun _ _ => ⟨by ptime, by ptime⟩) (μ := fun n x => law (commit n x))
    (fun _ _ _ => mem_support_law.2 ⟨_, rfl⟩) ?_ ?_ hiding' <;> simp only [mem_support_law]
  · exact (eventually_le_pow (Computes.pbound coins.oTime)).mono fun a long => long.mono fun n long x y ⟨r, hr⟩ =>
      ⟨(resize _ _ r, 0), by rwa [resize_resize long]⟩
  · refine binding.mono fun n binding x x' y ⟨r, hr⟩ ⟨r', hr'⟩ => ?_
    obtain rfl | rfl := F2.eq_zero_or_one x <;> obtain rfl | rfl := F2.eq_zero_or_one x'
    exacts [rfl, (binding r r' (hr.trans hr'.symm)).elim, (binding r' r (hr'.trans hr.symm)).elim, rfl]

/-- If decryption never fails, then a public key and a ciphertext determine the plaintext. -/
theorem HidesNothing.no_perfect_encryption (h : HidesNothing O) : ¬O.HasEncryption (fun _ => 0) Polynomially := by
  rintro ⟨p, s, c, E, hgen, henc, -, perfect, secure⟩
  obtain ⟨genCoins, gen, genFew, genTime, genPossible, genReaches⟩ := hgen.exists_sampler
  obtain ⟨encCoins, enc', encFew, encTime, encPossible, encReaches⟩ := Oracle.Samplable.exists_sampler henc
  have game : IsGame (Y := fun n => Str (p n) × Str (c n)) O fun n _ r =>
      (((gen n r.2.1).1, enc' ⟨n, (gen n r.2.1).1, r.1⟩ r.2.2), r.1) := .mk fun hn hr =>
    have pk := (genTime hn hr.snd.fst).post fun _ => PTime.fst
    (pk.pair (encTime (hn.sigma (X := fun n => Str (p n) × F2) (pk.pair (.of_ptime hr.fst))) hr.snd.snd)).pair
      (.of_ptime hr.fst)
  have lengths : O.Computes enc fun n => (p n, c n) :=
    (game.computes (.of_ptime .self) (.const (0 : Tape 0))).post fun _ h =>
    (ptime_length h.fst.fst).pair (ptime_length h.fst.snd)
  have short : Bounded enc fun n => Str (p n) × F2 := bounded_of_computes lengths <| by
    have : PTime (fun n => enc (p n, c n)) p := PTree.self.fst
    ptime
  refine h.not_hides game lengths (fun e h => ?_) (μ := fun n x => (E n).view fun _ => x) ?_ ?_ ?_ secure
  · have hp : PTime e p := h.fst
    have hc : PTime e c := h.snd
    exact ⟨by ptime, by ptime⟩
  all_goals simp only [Encryption.view, Law.mem_support_bind, Law.mem_support_map]
  · exact fun n _ r => ⟨_, genPossible n r.2.1, _, encPossible ⟨n, _, r.1⟩ r.2.2, rfl⟩
  · filter_upwards [eventually_le_pow genFew, eventually_forall_le_pow encFew short] with a long long'
    filter_upwards [long, long'] with n long long'
    rintro x _ ⟨k, hk, y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := genReaches n _ long k hk
    obtain ⟨r', rfl⟩ := encReaches ⟨n, _, x⟩ _ (long' _) y hy
    exact ⟨(r, r'), rfl⟩
  · -- A secret key for the public key decrypts the ciphertext to both plaintexts.
    filter_upwards [perfect] with n perfect
    have decrypts {x k y} (hk : k ∈ (E n).gen.support) (hy : y ∈ ((E n).enc k.1 x).support) : (E n).dec k.2 y = some x :=
      not_not.1 (never_of_ex_pr_nonpos (perfect x) hk hy)
    rintro x x' _ ⟨k, hk, y, hy, rfl⟩ ⟨k', -, y', hy', same⟩
    obtain ⟨pk, rfl⟩ := Prod.mk.inj same
    exact Option.some.inj ((decrypts hk hy).symm.trans (decrypts hk (pk ▸ hy')))

/-- The value of an injective function determines every bit of its input. -/
theorem HidesNothing.no_injective_oneWayFunction (h : HidesNothing O) : ¬O.HasInjectiveOneWayFunction := by
  rintro ⟨m, f, efficient, injective, secure⟩
  -- The view is `f z` and a vector `v`, and the secret is the inner product of `z` and `v`.
  have game : IsGame O fun n _ r => ((f n (resize _ n r.2.1), resize _ n r.2.2),
      resize _ n r.2.1 ⬝ᵥ resize _ n r.2.2) := .mk fun hn hr =>
    have z := hn.resize hr.snd.fst
    have v := hn.resize hr.snd.snd
    ((Oracle.Efficient.call efficient hn z).pair v).pair
      ((z.pair v).post fun _ h => .dotProduct (by ptime) (by ptime) h.fst h.snd)
  have lengths : O.Computes enc fun n => (m n, n) := (game.computes (.of_ptime .self) (.const (0 : Tape 0))).post fun _ h =>
    (ptime_length h.fst.fst).pair (ptime_length h.fst.snd)
  have attack := h.exists_circuit game lengths (fun e h => by
      have hm : PTime e m := h.fst
      have hn : PTime e fun n => n := h.snd
      exact ⟨by ptime, by ptime⟩)
    (injective.mono fun n inj _ r r' same => congrArg₂ (· ⬝ᵥ ·) (inj (Prod.mk.inj same).1) (Prod.mk.inj same).2)
  obtain ⟨a, ⟨c, often⟩, pos⟩ := (attack.and (eventually_gt_atTop 0)).exists
  obtain ⟨n, ⟨D, circuit, reads⟩, S, large, ε, small, secure⟩ :=
    (often.and_eventually (eventually_resists secure (k := fun n => n * n ^ c) (by ptime))).exists
  have inverts (z : Str n) (i) : D (f n z, Pi.single i 1) = z i := by
    simpa [resize_resize (Nat.le_self_pow pos.ne' n)] using reads (0, resize _ _ z, resize _ _ (Pi.single i 1))
  have success := secure (fun y i => D (y, Pi.single i 1))
    ((HasCircWith.pi_const fun i => circuit.comp_proj (by fun_prop)).mono (by simpa using large))
  rw [Law.pr_eq_one_iff.2 fun z _ => by simp only [inverts]] at success
  linarith

end PerfectCorrectness.Separation
