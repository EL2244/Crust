import OneWayHelp.Main
import OneWayHelp.Remarks.Guessing

/-! # Rounding the helper's security parameter makes no difference -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

/-- The helper's adversary is given a number `n` that rounds up to `κ`. Here only its wins at `n = κ` count, so it
learns nothing but the security parameter, as in the paper. -/
abbrev exactHelper : Primitive where
  Candidate := ∀ κ, Helper κ
  Implements := helper.Implements
  Adversary n := Attack (.ceil n)
  Breaks Z A d := Security.ordinary.Violated
    (fun n => (A n).ex fun B => if (Param.ceil n).val = n then (Z (.ceil n)).wins B else 0) d

/-- To break it is to break the helper. -/
theorem exactHelper_breaks {Z A d} (h : exactHelper.Breaks Z A d) : helper.Breaks Z A d :=
  Frequently.mono h fun _ le => le.trans (Law.ex_mono _ fun _ => by split_ifs; exacts [le_rfl, Law.pr_nonneg ..])

/-- The value of another type that has the same code. -/
def recode {X Y : Type} [Coded X] [Coded Y] (blank : Y) (x : X) : Y := (ofPrefix Y (encode x)).getD blank

@[polytime] theorem ptime_recode {α : Type} {e : α → Tree} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
    {y : ∀ a, Y a} {x : ∀ a, X a} (hY : Recognized e Y) (hy : PTime e y) (hx : PTime e x) :
    PTime e fun a => recode (y a) (x a) :=
  (PTime.ofPrefix hY hx.encode).optionGetD hy

/-- An attack, read at the parameter `κ'`. -/
def Attack.recode {κ : Param} (κ' : Param) (B : Attack κ) : Attack κ' :=
  ⟨fun c => OneWayHelp.recode (fun _ => none) (B.passwords (OneWayHelp.recode 0 c)),
    fun view => OneWayHelp.recode 0 (B.key (OneWayHelp.recode (0, fun _ => none) view))⟩

theorem wins_recode (Z : ∀ κ, Helper κ) {κ κ' : Param} (same : κ' = κ) (B : Attack κ) :
    (Z κ').wins (B.recode κ') = (Z κ).wins B := by
  subst same
  simp only [Attack.recode, recode, ofPrefix_encode, Option.getD_some]

section
variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {κ κ' : α → Param}

set_option synthInstance.maxSize 1024 in
theorem Offers.recode {B : ∀ a, Attack (κ a)} (hB : Offers e B O) (hκ : PTime e κ) (hκ' : PTime e κ') :
    Offers e (fun a => (B a).recode (κ' a)) O := by
  unfold Attack.recode
  exact .attack (by oracletime) (by oracletime)

theorem OffersRandom.recode {B : ∀ a, Law (Attack (κ a))} (hB : OffersRandom e B O) (hκ : PTime e κ)
    (hκ' : PTime e κ') : OffersRandom e (fun a => (B a).map (Attack.recode (κ' a))) O :=
  let ⟨r, g, hr, hg, eq⟩ := hB
  ⟨r, fun a ρ => (g a ρ).recode (κ' a), hr, hg.recode hκ.weaken hκ'.weaken,
    fun a => congrArg (·.map (Attack.recode (κ' a))) (eq a)⟩

/-- Two numbers may be guessed first. -/
theorem OffersRandom.guess_pair {r r' : α → ℕ} [∀ a, NeZero (r a)] [∀ a, NeZero (r' a)] {Ω : α → Type}
    [∀ a, Oracle (Ω a)] {B : ∀ a, ℕ → ℕ → Law (Ω a)} (hr : PTime e r) (hr' : PTime e r')
    (hB : OffersRandom (ext e fun _ => ℕ × ℕ) (fun p => B p.1 p.2.1 p.2.2) fun p => O p.1) :
    OffersRandom e (fun a => (guessIndex (r a)).bind fun n => (guessIndex (r' a)).bind fun t => B a n t) O :=
  (oppt_guessIndex hr).bind_offersRandom (S := fun p => (guessIndex (r' p.1)).bind fun t => B p.1 p.2 t) <|
    (oppt_guessIndex (O := fun p : Σ a, Fin (r a) => O p.1) hr'.weaken).bind_offersRandom (Ω := fun p => Ω p.1)
      (S := fun q => B q.1.1 q.1.2 q.2) <|
      hB.pull (fun q : Σ p : Σ a, Fin (r a), Fin (r' p.1) => ⟨q.1.1, q.1.2.val, q.2.val⟩)
        (PTree.self.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd))

end

/-- The adversary guesses the number. -/
theorem reduces_exactHelper : Reduces helper exactHelper (fun Z => Z) .univ := by
  refine reduces_of_lengthwise (fun Z n => (Z (.ceil n)).wins)
    (fun Z n B => if (Param.ceil n).val = n then (Z (.ceil n)).wins B else 0) (fun _ _ _ => id) (fun _ _ _ => id)
    (fun _ _ _ => by split_ifs; exacts [Law.pr_nonneg .., le_rfl]) (fun _ ℓ _ B => .pure (B.recode (.ceil ℓ)))
    (fun _ _ _ _ _ e O _ ℓ n B _ hℓ hn hB => .pure ?_) (fun n => (Param.ceil n).val) (k := 1)
    (fun n => (Nat.lt_succ_of_le (Param.le_ceil n)).trans_eq (pow_one _).symm) (.of_forall fun n Z B => ?_)
  · exact hB.recode (ptime_ceil hn) (ptime_ceil hℓ)
  · rw [Law.ex_pure, ite_eq_left (congrArg Subtype.val (Param.ceil_val _)), wins_recode Z (Param.ceil_val _)]
    exact le_add_of_nonneg_right (by positivity)

/-- The two primitives have the same secure implementations. -/
theorem exactHelper_secure_iff {Z} (valid : helper.Implements Z) :
    exactHelper.SecureRelativeTo Z Z ↔ helper.SecureRelativeTo Z Z :=
  ⟨preservesSecurity_of_reduces reduces_exactHelper.single shortAnswers_helper presentable_attacks Z valid,
    fun secure A hA d => mt exactHelper_breaks (secure A hA d)⟩

/-- Given `κ` and `κᵈ`, guess the numbers `n` and `nᵈ` for an adversary that needs them. -/
def guessing (S : ∀ p : ℕ × ℕ, Law (Attack (.ceil p.1))) (p : ℕ × ℕ) : Law (Attack (.ceil p.1)) :=
  (guessIndex ((p.1 + 1) ^ 1)).bind fun n => (guessIndex (p.2 + 1)).bind fun t =>
    (S (n, t)).map (Attack.recode (.ceil p.1))

theorem offersRandom_guessing {Ω Q A : Type} [Coded Q] [Coded A] {O : Ω → Q → A}
    {S : Ω → ∀ p : ℕ × ℕ, Law (Attack (.ceil p.1))}
    (hS : OffersRandom (fun a : Ω × ℕ × ℕ => enc a.2) (fun a => S a.1 a.2) fun a => O a.1) :
    OffersRandom (fun a : Ω × ℕ × ℕ => enc a.2) (fun a => guessing (S a.1) a.2) fun a => O a.1 :=
  have hm : PTime (fun a : Ω × ℕ × ℕ => enc a.2) fun a => a.2.1 := PTree.self.fst
  have hT : PTime (fun a : Ω × ℕ × ℕ => enc a.2) fun a => a.2.2 := PTree.self.snd
  have hn : PTime (ext (fun a : Ω × ℕ × ℕ => enc a.2) fun _ => ℕ × ℕ) fun p => p.2.1 := PTime.var.fst
  OffersRandom.guess_pair (O := fun a : Ω × ℕ × ℕ => O a.1) (Ω := fun a => Attack (.ceil a.2.1))
    (B := fun a n t => (S a.1 (n, t)).map (Attack.recode (.ceil a.2.1))) (hm.succ.powConst 1) hT.succ
    ((hS.pull (fun p : Σ _ : Ω × ℕ × ℕ, ℕ × ℕ => (p.1.1, p.2)) PTree.self.snd).recode (ptime_ceil hn)
      (ptime_ceil hm.weaken))

theorem breaks_guessing {Z : ∀ κ, Helper κ} {S : ∀ p : ℕ × ℕ, Law (Attack (.ceil p.1))} {d d' : ℕ}
    (h : helper.Breaks Z (fun n => S (n, n ^ d)) d') : ∃ d', exactHelper.Breaks Z (fun n => guessing S (n, n ^ d)) d' := by
  let score (m : ℕ) (B : Attack (.ceil m)) : ℝ := if (Param.ceil m).val = m then (Z (.ceil m)).wins B else 0
  have nonneg (m : ℕ) (B : Attack (.ceil m)) : 0 ≤ score m B := by
    simp only [score]
    split_ifs
    exacts [Law.pr_nonneg .., le_rfl]
  let w (m n t : ℕ) : ℝ := (S (n, t)).ex fun B => score m (B.recode (.ceil m))
  have nonneg' (m n t : ℕ) : 0 ≤ w m n t := Law.ex_nonneg _ _ fun _ => nonneg ..
  let v (m n : ℕ) : ℝ := (guessIndex (m ^ d + 1)).ex fun t => w m n t
  obtain ⟨c, loss⟩ := (polyBounded_of_pbound (s := fun n => 2 * ((Param.ceil n).val ^ d + 1)) (by ptime)).exists_le_pow
  refine violated_guess (u := fun n => v (Param.ceil n).val n) (v := v) (φ := fun n => (Param.ceil n).val) (k := 1)
    (d := d' + c) (fun _ _ => Law.ex_nonneg _ _ fun _ => nonneg' ..)
    (fun n => (Nat.lt_succ_of_le (Param.le_ceil n)).trans_eq (pow_one _).symm)
    (.of_forall fun _ => le_add_of_nonneg_right (by positivity)) (Frequently.mp h ?_)
  filter_upwards [eventually_ge_atTop 2] with n large wins
  have guessed := le_ex_guessIndex (φ := fun t : Fin ((Param.ceil n).val ^ d + 1) => w (Param.ceil n).val n t)
    (fun _ => nonneg' ..) ⟨n ^ d, Nat.lt_succ_of_le (Nat.pow_le_pow_left (Param.le_ceil n) d)⟩
  have same : w (Param.ceil n).val n (n ^ d) = (S (n, n ^ d)).ex (Z (.ceil n)).wins :=
    Law.ex_congr _ fun B => (ite_eq_left (congrArg Subtype.val (Param.ceil_val _))).trans (wins_recode Z (Param.ceil_val _) B)
  have factor : 2 * (((Param.ceil n).val ^ d + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ c := mod_cast loss n large
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [pow_add, ← div_div, div_le_iff₀' (pow_pos pos c)]
  exact wins.trans (same.ge.trans (guessed.trans
    (mul_le_mul_of_nonneg_right factor (Law.ex_nonneg _ _ fun _ => nonneg' ..))))

open Basic in
/-- The reduction of Theorem 5.1(a), with these guesses. -/
theorem exists_exactReduction (G : Generator) {k : ℕ} (two : 2 ≤ k) (seed : ∀ ℓ, 2 ≤ ℓ → G.seed ℓ ≤ ℓ ^ k)
    {Ω Q A : Type} [Coded Q] [Coded A] {O : Ω → Q → A} {x : Ω → Ingredients} {E : Ω → ℕ → Law Eavesdropper}
    (hx : Offers (fun _ => .nil) x O)
    (hE : OffersRandom (fun p : Ω × ℕ => enc p.2) (fun p => E p.1 p.2) fun p => O p.1) :
    ∃ S : Ω → ∀ p : ℕ × ℕ, Law ((Str p.1 → Str p.1) × Attack (.ceil p.1)),
      (OffersRandom (fun a : Ω × ℕ × ℕ => enc a.2) (fun a => S a.1 a.2) fun a => O a.1) ∧
      ∀ ω (s : Security) d, helper.Implements (x ω).2 →
        s.Violated (fun ℓ => (E ω ℓ).ex (construction G k (x ω) ℓ).guessed) d →
        ∃ d', ((OWF s).joint exactHelper).Breaks (x ω) (fun n => S ω (n, n ^ d)) d' := by
  obtain ⟨S, hS, works⟩ := exists_reduction G two seed hx hE
  refine ⟨fun ω p => ((S ω p).map Prod.fst).prod (guessing (fun p => (S ω p).map Prod.snd) p),
    hS.fst.prod (offersRandom_guessing (S := fun ω p => (S ω p).map Prod.snd) hS.snd), fun ω s d valid succeeds => ?_⟩
  simp only [Primitive.joint, Law.prod_map_fst, Law.prod_map_snd]
  obtain ⟨d', first | second⟩ := works ω s d valid succeeds
  · exact ⟨d', .inl first⟩
  · exact (breaks_guessing (S := fun p => (S ω p).map Prod.snd) second).imp fun _ => .inr

open Basic in
/-- So Theorem 5.1(a) does not depend on the rounding. -/
theorem together_with_exactHelper : ∃ C : (∀ ℓ, Str ℓ → Str ℓ) × (∀ κ, Helper κ) → ℕ → Exchange,
    (∀ x ℓ, (C x ℓ).messages = 3) ∧ ∀ ε s, AgreementInRange ε →
      IsConstruction (KA ε s) ((OWF s).joint exactHelper) C ∧
      HasSingleBlackBoxProof (KA ε s) ((OWF s).joint exactHelper) C ∧
      ∀ x, ((OWF s).joint exactHelper).Implements x → PreservesSecurityOf (KA ε s) ((OWF s).joint exactHelper) C x := by
  obtain ⟨G⟩ := exists_generator
  obtain ⟨k, two, seed⟩ := G.exists_exponent
  refine ⟨construction G k, fun _ _ => rfl, fun ε s range =>
    ⟨⟨blackBox_construction G k, fun x valid ℓ => (range.imperfect ℓ).trans (le_agreement G two valid.2 ℓ)⟩, ?_,
      preservesSecurity_of_reduces (fun d => ?_) shortAnswers_ingredients presentable_pairs⟩⟩
  · have short := shortAnswers_ingredients.prod (shortAnswers_eavesdroppers (ptime_keyLength k))
    have both := short.offers_cut (fun _ => .nil) (fun ω => ω)
      (fun ω => (ω.1, fun ℓ t => (ω.2 ℓ t).take (keyLength k ℓ))) fun _ q => by cases q <;> rfl
    obtain ⟨S, hS, works⟩ := exists_exactReduction G two seed
      (E := fun ω ℓ => .pure fun t => (ω.2 ℓ t).take (keyLength k ℓ)) both.fst
      (.pure ((both.snd.pull (e' := fun p : _ × ℕ => enc p.2) Prod.fst (.const _)).apply (i := Prod.snd) PTree.self))
    refine ⟨S, short.blackBoxPPT ⟨⟨(0, 0), Sum.inl (0 : Str 0)⟩, Recognized.nat.prod .nat,
      presentable_pairs.answer.pull Prod.fst PTree.self.fst⟩ hS, fun d x E valid succeeds => works (x, E) s d valid.2 ?_⟩
    have le (ℓ : ℕ) := guessed_le_take G k x ℓ (E ℓ)
    cases s
    exacts [Frequently.mono succeeds fun ℓ h => h.trans (le ℓ), Eventually.mono succeeds fun ℓ h => h.trans (le ℓ)]
  · intro Ω X Y _ _ O x E hx hE
    obtain ⟨S, hS, works⟩ := exists_exactReduction G two seed hx hE
    have hn : PTime (fun p : Ω × ℕ => enc p.2) fun p => p.2 := PTree.self
    refine ⟨fun ω n => S ω (n, n ^ d), hS.pull (fun p : Ω × ℕ => (p.1, p.2, p.2 ^ d)) (hn.pair (hn.powConst d)), ?_⟩
    rintro ω d' (rfl : d' = d) valid
    exact works ω s d' valid.2

/-- Nor do parts (b) and (c). -/
theorem exactHelper_alone :
    (∀ s, ¬ParameterAwareFullyBlackBox (OWF s) exactHelper ∧
      ∀ ε, AgreementInRange ε → ¬ParameterAwareFullyBlackBox (KA ε s) exactHelper) ∧
    ¬ForallExistsSemiBlackBox (OWF .ordinary) exactHelper ∧
      ∀ ε, AgreementInRange ε → ¬ForallExistsSemiBlackBox (KA ε .ordinary) exactHelper :=
  have fully {P : Primitive} : ParameterAwareFullyBlackBox P exactHelper → ParameterAwareFullyBlackBox P helper :=
    fun ⟨C, built, proof⟩ => ⟨C, built, fun d => (proof d).imp fun _ h =>
      ⟨h.1, fun x A valid breaks => (h.2 x A valid breaks).imp fun _ => exactHelper_breaks⟩⟩
  have semi {P : Primitive} : ForallExistsSemiBlackBox P exactHelper → ForallExistsSemiBlackBox P helper :=
    fun h Z valid => (h Z valid).imp fun _ h =>
      ⟨h.1, h.2.1, fun secure => h.2.2 fun A hA d => mt exactHelper_breaks (secure A hA d)⟩
  ⟨fun s => (noFullyBlackBoxReduction s).imp (mt fully) fun h ε range => mt fully (h ε range),
    noSemiBlackBoxReduction.imp (mt semi) fun h ε range => mt semi (h ε range)⟩

end OneWayHelp
