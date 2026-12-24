import OneWayHelp.Remarks.Hashing

/-! # Tests of the definitions in the remarks -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Function Shared Filter

/-- There are injective trapdoor functions, if insecure ones: the value may be the input itself. -/
theorem trapdoor_can_be_implemented {c : ℕ} (pos : 0 < c) : ∃ T, (TDF c).Implements T :=
  ⟨fun _ => ⟨id, fun q => substring 0 _ q.2, fun q => substring 0 _ q.2⟩,
    fun ℓ _ => substring_substring (Nat.le_self_pow pos.ne' ℓ)⟩

/-- No part of an implementation or an adversary is left out of its oracle. -/
theorem ask_determines_remarks (s : Security) (c : ℕ) : ∀ P ∈ [AnyLengthOWF s, CRHF c, TDF c],
    Injective (ask (Ω := P.Candidate)) ∧ ∀ n, Injective (ask (Ω := P.Adversary n)) := by
  refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩ <;>
    refine ⟨ask_injective_family fun ℓ => ?_, fun _ => injective_id⟩
  · exact injective_id
  · exact fun _ _ eq => congrArg₂ HashFamily.mk (eq_of_sumMap_eq eq).1 (eq_of_sumMap_eq eq).2
  · rintro ⟨⟩ ⟨⟩ eq
    rw [Trapdoor.mk.injEq]
    exact (eq_of_sumMap_eq eq).imp_right eq_of_sumMap_eq

/-- The strict notion of a fully black-box reduction implies the parameter-aware one. -/
theorem FullyBlackBox.parameterAware {P Q : Primitive} (h : FullyBlackBox P Q) : ParameterAwareFullyBlackBox P Q :=
  let ⟨C, built, S, efficient, works⟩ := h
  ⟨C, built, fun d => ⟨S, efficient, works d⟩⟩

/-- A parameter-aware reduction is one of those whose machines may depend on the oracle. -/
theorem ParameterAwareFullyBlackBox.forallExists {P Q : Primitive} (h : ParameterAwareFullyBlackBox P Q) :
    ForallExistsFullyBlackBox P Q :=
  let ⟨C, ⟨efficient, implements⟩, proof⟩ := h
  fun x valid => ⟨C, efficient, implements x valid, fun d A breaks =>
    let ⟨S, hS, works⟩ := proof d
    ⟨S, hS, works x A valid breaks⟩⟩

/-- So under the strict notion the helper alone still gives nothing (Section 5.2). -/
theorem not_fullyBlackBox (s : Security) :
    ¬FullyBlackBox (OWF s) helper ∧ ∀ ε, AgreementInRange ε → ¬FullyBlackBox (KA ε s) helper :=
  (noFullyBlackBoxReduction s).imp (mt FullyBlackBox.parameterAware) fun h ε range =>
    mt FullyBlackBox.parameterAware (h ε range)

/-! ## Hash functions can be secure beside the helper -/

/-- The hash function that ignores its key and keeps half of the value of a length-preserving function. -/
def FunctionTable.toHash (c : ℕ) (t : FunctionTable) (ℓ : ℕ) : HashFamily ℓ (ℓ ^ c) :=
  ⟨id, fun q => substring 0 ℓ (t ⟨2 * ℓ, q.2⟩)⟩

theorem presentable_collisions (c : ℕ) : Presentable (CRHF c).Adversary :=
  ⟨⟨0, (0 : Str (2 * 0) × Str (2 * 0))⟩, .nat, (by ptime : Recognized enc fun ℓ : ℕ => Str (2 * ℓ) × Str (2 * ℓ))⟩

/-- For most oracles, half of a random function is collision resistant, by the birthday bound. -/
theorem mostly_collisionResistant (c : ℕ) {Ω : Type} [Oracle Ω] {Φ : World → FunctionTable → Ω}
    (cheap : Cheap Sigma.fst Φ) : HoldsExcept FunctionTable.random (1 / 4) fun ω =>
      (CRHF c).SecureRelativeTo (Φ ω.1 ω.2) (FunctionTable.toHash c ω.2) := by
  have := countable_adversaries (Ω := Ω) (Θ := (CRHF c).Adversary) fun _ => injective_id
  have (n : ℕ) : Nonempty (Answer ((CRHF c).Adversary n)) := ⟨(0 : Str (2 * n) × Str (2 * n))⟩
  choose q poly coins B draws reads using fun A : {A : Ω → ∀ n, Law ((CRHF c).Adversary n) // BlackBoxPPT A} =>
    cheap.reads A.2 (by polytime : Bounded enc fun n : ℕ => Str (n ^ c))
  refine (HoldsExcept.negligible
    (fun A n ω => (unif _).ex fun r => (FunctionTable.toHash c ω.2 n).collides (B A n ω.1 ω.2 r))
    (fun _ _ _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (fun A n => ?_) fun A => ?_).imp fun ω h A hA d => by
      have same (n : ℕ) : A (Φ ω.1 ω.2) n = _ := draws ⟨A, hA⟩ n ω.1 ω.2
      simpa only [CRHF, same, ex_law] using h ⟨A, hA⟩ d
  · refine ((IsLocallyConstant.iff_eventually_eq _).2 fun ω => ?_).continuous
    filter_upwards [eventually_all.2 fun v => eventually_same_entry ω ⟨2 * n, v⟩,
      eventually_all.2 fun r => eventually_all.2 fun k : Str (n ^ c) => (reads A n r k).eventually_eq ω]
      with ω' table same
    exact Law.ex_congr _ fun r => congrArg₂ HashFamily.collides
      (congrArg (HashFamily.mk id) (funext fun p => congrArg (substring 0 n) (table p.2))) (funext (same r))
  · refine ⟨fun n => (q A n + 2) ^ 2, by have := poly A; fun_prop, fun n => ?_⟩
    filter_upwards [eventually_all.2 fun v => eventually_entry (⟨2 * n, v⟩ : Σ ℓ, Str ℓ)] with part drawn
    rw [Law.ex_comm]
    refine Law.ex_le_const _ fun r => (FunctionTable.ex_random drawn _).trans_le (Law.ex_le_const _ fun ω => ?_)
    have algorithm (k : Str (n ^ c)) : ∃ C : QueryAlg (Str (2 * n)) (Str (2 * n)) (Str (2 * n) × Str (2 * n)),
        C.AtMost (q A n) ∧ ∀ f, C.run f = B A n ω.1 (ω.2.set f) r k := (reads A n r k).exists_queryAlg ω.1 ω.2 (2 * n)
    choose C few runs using algorithm
    have rare (v : Str n) : (unif (Str (2 * n))).pr (substring 0 n · = v) ≤ 1 / 2 ^ n := by
      refine ((pr_substrings (n := 2 * n) (a := n) (b := 0) (by omega) fun u _ => u = v).trans ?_).le
      simp only [Law.pr, Law.ex_const]
      exact pr_str_eq v
    have each (k : Str (n ^ c)) : ((unif (Str (2 * n) → Str (2 * n))).pr fun f => ((C k).run f).1 ≠ ((C k).run f).2 ∧
        substring 0 n (f ((C k).run f).1) = substring 0 n (f ((C k).run f).2)) ≤ (q A n + 2).choose 2 * (1 / 2 ^ n) := by
      have check : ((C k).bind fun x => QueryAlg.ask x.1 fun _ => QueryAlg.query x.2).AtMost (q A n + 2) :=
        (few k).bind fun _ => by simp
      exact (Law.pr_mono _ fun f h => ⟨((C k).run f).1, by simp, ((C k).run f).2, by simp, h⟩).trans
        (check.pr_collision_le (h := fun _ y => substring 0 n y) (by positivity) fun _ => rare)
    refine le_of_eq_of_le ?_ ((Law.ex_le_const (unif (Str (n ^ c))) each).trans ?_)
    · simp only [HashFamily.collides, FunctionTable.toHash, FunctionTable.set_self, runs]
      exact Law.ex_comm ..
    · have : ((q A n + 2).choose 2 : ℝ) ≤ ((q A n + 2) ^ 2 : ℕ) := mod_cast Nat.choose_le_pow ..
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Relative to some oracle, a hash function and the helper are both secure. -/
theorem hash_and_helper_can_be_secure (c : ℕ) :
    ∃ x, ((CRHF c).joint helper).Implements x ∧ ((CRHF c).joint helper).SecureRelativeTo x x := by
  have cheap : Cheap Sigma.fst fun Z (t : FunctionTable) => (t.toHash c, Z.toHelper) :=
    cheap_pair (E := FunctionTable.toHash c) (b := fun n => 2 * n) (by fun_prop) (fun _ _ => Nat.mul_le_mul_left 2) fun n =>
      Sum.rec (fun k => ⟨⟨2 * n, 0⟩, fun _ => Sum.inl k, le_rfl, fun _ => rfl⟩)
        fun p => ⟨⟨2 * n, p.2⟩, fun y => Sum.inr (substring 0 n y), le_rfl, fun _ => rfl⟩
  have secure := cheap.mostly_secure (ν := fun p _ => unif (Str p.1)) .id monotone_id
    fun _ _ => .of_eq (by positivity) fun _ _ => rfl
  obtain ⟨⟨Z, t⟩, accurate, resistant, secure⟩ :=
    ((mostly_accurate _).and ((mostly_collisionResistant c cheap).and secure)).exists (by norm_num)
  exact ⟨(FunctionTable.toHash c t, World.toHelper Z), ⟨trivial, fun κ => (accurate κ).hasTables⟩,
    resistant.joint secure ((HashFamily.shortAnswers c).prod_id shortAnswers_helper) (presentable_collisions c)
      presentable_attacks⟩

/-- A constant function is not collision resistant. -/
theorem hash_can_be_insecure (c : ℕ) : ∃ H, ¬(CRHF c).SecureRelativeTo H H := by
  have hn : PTime (fun p : (CRHF c).Candidate × ℕ => enc p.2) fun p => p.2 := PTree.self
  have efficient : BlackBoxPPT fun (_ : (CRHF c).Candidate) (n : ℕ) =>
      Law.pure fun _ : Str (n ^ c) => (((fun _ => 0), fun _ => 1) : Str (2 * n) × Str (2 * n)) :=
    have pair : PTime (ext (fun p : (CRHF c).Candidate × ℕ => enc p.2) fun p => Str (p.2 ^ c)) fun p =>
        (((fun _ => 0), fun _ => 1) : Str (2 * p.1.2) × Str (2 * p.1.2)) := by ptime
    (HashFamily.shortAnswers c).blackBoxPPT (presentable_collisions c) (.pure pair.oTime)
  refine ⟨fun _ => ⟨id, fun _ => 0⟩,
    fun secure => secure _ efficient 0 ((eventually_gt_atTop 0).mono fun n pos => ?_).frequently⟩
  rw [pow_zero, div_one]
  exact (Law.pr_eq_one _ fun _ => ⟨fun h => zero_ne_one (congrFun h ⟨0, by omega⟩), rfl⟩).ge

/-! ## One-way functions need not preserve lengths -/

instance (priority := low) {ℓ m : ℕ} : Oracle (Str ℓ → Str m) := ⟨id⟩

/-- One-way functions with values of `ℓᶜ` bits. -/
abbrev WideOWF (c : ℕ) : Primitive where
  Candidate := ∀ ℓ, Str ℓ → Str (ℓ ^ c)
  Implements _ := True
  Adversary ℓ := Str (ℓ ^ c) → Str ℓ
  Breaks f A d := Security.ordinary.Violated (fun ℓ => (A ℓ).ex (inverts (f ℓ))) d

namespace WideOWF
variable (c : ℕ)

/-- The length-preserving function ignores most of its input and pads its value. -/
def toFunction (f : (WideOWF c).Candidate) (n : ℕ) (v : Str n) : Str n :=
  substring 0 n (f ((c + 1).nthRoot n) (substring 0 _ v))

theorem shortAnswers : ShortAnswers (WideOWF c).Candidate fun r => r :=
  shortAnswers_family ⟨0, (0 : Str 0)⟩ .nat (by ptime : Recognized enc fun ℓ : ℕ => Str ℓ)
    (by ptime : Bounded enc fun ℓ : ℕ => Str (ℓ ^ c))

theorem blackBox_toFunction : BlackBox (toFunction c) := by
  have run {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {ℓ m n : α → ℕ}
      {f : ∀ a, Str (ℓ a) → Str (m a)} (hℓ : PTime e ℓ) (hn : PTime e n)
      (hf : Offers e f O) : Offers e (fun a (v : Str (n a)) => substring 0 (n a) (f a (substring 0 _ v))) O := by
    replace hf : OTime (ext e fun a => Str (ℓ a)) (fun p => f p.1 p.2) fun p => O p.1 := hf
    exact offers_function.2 (by oracletime)
  have hn : PTime (fun p : (WideOWF c).Candidate × ℕ => enc p.2) fun p => p.2 := PTree.self
  have hℓ := hn.nthRoot (c + 1)
  exact (shortAnswers c).blackBox presentable_functions (run hℓ hn (((shortAnswers c).offers _ Prod.fst).apply hℓ) :)

theorem reduces : Reduces (OWF .ordinary) (WideOWF c) (toFunction c) .univ := by
  refine reduces_of_lengthwise (fun f n => inverts (f n)) (fun f ℓ => inverts (f ℓ)) (fun _ _ _ => id) (fun _ _ _ => id)
    (fun _ _ _ => Law.pr_nonneg ..) (fun _ ℓ n I => .pure fun y => substring 0 ℓ (I (substring 0 n y)))
    (fun _ _ _ _ _ e O _ ℓ n I _ hℓ hn hI => .pure ?_) (c + 1).nthRoot
    (Nat.lt_pow_nthRoot_add_one (Nat.succ_ne_zero _)) ?_
  · replace hI := offers_function.1 hI
    change OTime (ext e fun a => Str (ℓ a ^ c)) (fun p => substring 0 (ℓ p.1) (I p.1 (substring 0 (n p.1) p.2))) _
    oracletime
  filter_upwards [eventually_ge_atTop 1] with n large f I
  have pos : 1 ≤ (c + 1).nthRoot n := (Nat.le_nthRoot_iff (by omega)).2 (by simpa using large)
  have le := Nat.pow_nthRoot_le (n := c + 1) (a := n) (.inl (by omega))
  unfold toFunction
  generalize (c + 1).nthRoot n = ℓ at pos le
  refine le_add_of_le_of_nonneg ((pr_substrings (n := n) (a := ℓ) (b := 0) ((Nat.le_self_pow (by omega) ℓ).trans le)
    fun u _ => substring 0 n (f ℓ (substring 0 ℓ (I (substring 0 n (f ℓ u))))) = substring 0 n (f ℓ u)).trans_le ?_)
    (by positivity)
  simp only [Law.pr, Law.ex_const]
  refine Law.pr_mono (unif (Str ℓ)) fun u h => ?_
  simpa only [substring_substring ((Nat.pow_le_pow_right pos c.le_succ).trans le)] using
    congrArg (substring 0 (ℓ ^ c)) h

end WideOWF

open Basic WideOWF in
/-- Corollary 7.6(a) holds for these functions too. -/
theorem wideFunctions_not_useless (c : ℕ) {ε : ℕ → ℝ} (range : AgreementInRange ε) {𝒵 : Set Primitive}
    (mem : helper ∈ 𝒵) : ∀ X ∈ [ParameterAwareFullyBlackBox, SemiBlackBox, ForallExistsSemiBlackBox],
      ∀ Y ∈ [ParameterAwareFullyBlackBox, SemiBlackBox, ForallExistsSemiBlackBox],
        ¬Useless X Y (WideOWF c) (KA ε .ordinary) 𝒵 := by
  obtain ⟨G⟩ := exists_generator
  obtain ⟨k, two, seed⟩ := G.exists_exponent
  let C (x : ((WideOWF c).joint helper).Candidate) := construction G k (toFunction c x.1, x.2)
  have short := (shortAnswers c).prod_id shortAnswers_helper
  have presentable : Presentable ((WideOWF c).joint helper).Adversary :=
    ⟨⟨0, Sum.inr (Sum.inr 0)⟩, .nat, presentable_functions.answer.sum presentable_attacks.answer⟩
  have hx := short.offers (fun p : _ × ℕ => enc p.2) Prod.fst
  have built : IsConstruction (KA ε .ordinary) ((WideOWF c).joint helper) C :=
    ⟨short.blackBox presentable_exchanges (((blackBox_construction G k).offers
        (((blackBox_toFunction c).offers hx.fst).pair hx.snd)).apply (i := Prod.snd) PTree.self :),
      fun x valid ℓ => (range.imperfect ℓ).trans (le_agreement G two (x := (toFunction c x.1, x.2)) valid.2 ℓ)⟩
  have composed (d : ℕ) : Reduces (KA ε .ordinary) ((WideOWF c).joint helper) C {d} :=
    (Basic.reduces G two seed ε _ d).replace (WideOWF.reduces c) ⟨blackBox_toFunction c, fun _ _ => trivial⟩
  refine not_useless_of_helps noFullyBlackBoxReduction noSemiBlackBoxReduction range mem ⟨C, built, fun d => ?_⟩
    ⟨C, built, preservesSecurity_of_reduces composed short presentable⟩
  obtain ⟨S, efficient, works⟩ := (composed d).exists_machine short presentable
    (shortAnswers_eavesdroppers (ptime_keyLength k)) (fun E ℓ t => (E ℓ t).take (keyLength k ℓ)) (fun _ _ => rfl)
    fun _ _ _ succeeds => Frequently.mono succeeds fun _ h => h.trans (guessed_le_take ..)
  exact ⟨S, efficient, works d rfl⟩

end OneWayHelp
