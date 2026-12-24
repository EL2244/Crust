import EitherKEM.Combiner.Reduction
/-!
# Real keys and uniform strings (Steps 2 and 3 of Theorem 10.4)

If the two attackers are given the real keys of the hard component, they stage Eve's real game and her random game.
If they are given uniform strings, they behave alike.
-/
noncomputable section
namespace EitherKEM.Combiner.Hybrid
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
variable {P : Params} {Coins PK CT Coins' PK' CT' Aux : Type} {J : ℕ} {u : Usage} {δ : ℝ}
  (S : Hybrid P Coins PK CT Coins' PK' CT' Aux) {eve : Eve P (PK ⊕ PK') (CT ⊕ CT') J}
  (ω : Secrets Coins J) (ω' : Secrets Coins' J)

/-! ## Real keys -/

/-- If all challenges decrypt, the staged answer is wrong only for a query with a second ciphertext. -/
theorem staged_agrees (hash) {a : Run P PK CT J} (correct : a.Correct) :
    AgreeButForSecond (· ∘ inr) (S.honestAnswer hash a) (S.stagedAnswer hash (keyed hash a.key) a) := by
  intro b ct opened no_second
  rw [stagedAnswer]
  split_ifs with challenge refused
  · exact ite_eq_left challenge
  · obtain ⟨c, same⟩ := refused
    obtain ⟨part, key⟩ := Prod.mk.inj same
    exact (challenge ⟨c, by rw [part, ← no_second c key.symm]; exact Sum.elim_comp_inl_inr ct⟩).elim
  cases found : firstMatch a.ct (ct ∘ inl) with
  | none => rfl
  | some c =>
    rw [honestAnswer, ite_eq_right challenge, ← of_firstMatch_some found, correct c]
    rfl

/-- The hard component and the final hash ignore the heads of the other component. -/
theorem ignores_heads (H E G) : let H' := S.heads.keys.write (S.heads.preKeys.write H E) G
    (S.hard.run ω H', S.final.read H') = (S.hard.run ω H, S.final.read H) := by
  have one {α κ : Type} (R : Region P α κ) (within : R.domain ∈ S.domains') (H F) :
      (S.hard.run ω (R.write H F), S.final.read (R.write H F)) = (S.hard.run ω H, S.final.read H) :=
    Prod.ext (S.hard_uses R (S.separate.2.2 _ within) ω H F)
      (S.final.read_congr (R.agree_write H F fun same => S.separate.2.1 (same ▸ within)))
  exact (one _ S.heads.within.2 _ G).trans (one _ S.heads.within.1 H E)

/-- **Step 2.** With real keys, the staged game differs from Eve's own in second ciphertexts and decryption failures. -/
theorem real_keys (observer : ∀ pk ζ ct key, Observer u (eve pk ζ ct key)) (few : J < 2 ^ min P.keyLength 320)
    (rarely : ∀ σ x, (unif P.Hash).pr (¬ S.hard.Agrees · σ x) ≤ δ) (strings) :
    |S.hard.average ω (S.honest eve ω' strings) - S.hard.average ω (S.reduction eve ω' strings)| ≤
      (4 * u.notices (J * headChance P) + J ^ 2 * headChance P) + J * δ := by
  let between hash (a : Run P PK CT J) :=
    if a.Correct then S.stagedAnswer hash (keyed hash a.key) a else S.honestAnswer hash a
  refine (abs_sub_le _ (S.hard.average ω fun H a =>
    S.play eve ω' strings (keyed (S.final.read H) a.key) (between (S.final.read H) a) H a.toView) _).trans
    (add_le_add ?_ ?_)
  · have close := second_ciphertexts S.heads ω' few (fun ct : Bits (CT ⊕ CT') => ct ∘ inr)
      (fun H => (S.hard.run ω H, S.final.read H)) (S.ignores_heads ω)
      (fun r b H D => r.1.elim 0 fun a => S.present eve strings (keyed r.2 a.key) a.toView b H D)
      (fun r _ => observer_elim r.1 fun _ => observer ..)
      (fun r => r.1.elim 0 (S.honestAnswer r.2)) (fun r => r.1.elim 0 (between r.2)) <| by
        rintro ⟨_ | a, hash⟩
        · exact fun _ _ _ _ => rfl
        dsimp only [Option.elim, between]
        split_ifs with correct
        exacts [S.staged_agrees hash correct, fun _ _ _ _ => rfl]
    refine le_of_eq_of_le (congrArg₂ (fun x y => |x - y|) ?_ ?_) close
    all_goals
      refine Law.ex_congr _ fun H => ?_
      dsimp only
      cases S.hard.run ω H
      · cases S.other.run ω' H <;> rfl
      · rfl
  · have isProb (ψ answer H a) : S.play eve ω' strings ψ answer H a ∈ Set.Icc 0 1 :=
      elim_mem_Icc _ fun _ => (observer ..).isProb _ _
    refine le_trans (abs_ex_sub_le_pr _ _ (fun _ => elim_mem_Icc _ fun _ => isProb ..)
      (fun _ => elim_mem_Icc _ fun _ => isProb ..) fun H good => ?_) (S.hard.pr_not_correct rarely ω)
    cases run : S.hard.run ω H with
    | none => rfl
    | some a =>
      exact congrArg (S.play eve ω' strings _ · H a.toView) (ite_eq_left (by_contra fun fails => good ⟨a, run, fails⟩))

/-! ## Uniform strings -/

variable [Finite Aux]

variable (eve) in
/-- The staged game with a random function in place of the hashes of the keys. -/
def ideal (strings : Option (Fin J → Key P)) : ℝ :=
  (unif P.Hash).ex fun H => (unif (Fin J × Key P × Bits Aux → Key P)).ex fun ψ =>
    (S.hard.run ω H).elim 0 (S.staged eve ω' strings ψ H)

/-- **Step 3.** Uniform keys are hidden inputs of the final hash, so their hashes might as well be a random function. -/
theorem uniform_keys (observer : ∀ pk ζ ct key, Observer u (eve pk ζ ct key)) (strings) :
    |(unif (Fin J → Key P)).ex (fun key => S.hard.average ω fun H a => S.reduction eve ω' strings H { a with key }) -
      S.ideal eve ω ω' strings| ≤ u.notices (J / 2 ^ P.keyLength) + J ^ 2 / 2 ^ P.keyLength := by
  have hidden := hidden_inputs (u := u) S.final (unif (Fin J → Key P))
    (fun key (p : Fin J × Key P × Bits Aux) => (key p.1, p.2)) (p := J / 2 ^ P.keyLength) (by positivity) ?unlikely
    (fun H ψ => (S.hard.run ω H).elim 0 (S.staged eve ω' strings ψ H)) ?probes
  case unlikely =>
    intro input
    have guess (c : Fin J) : (unif (Fin J → Key P)).pr (· c = input.1) ≤ 1 / 2 ^ P.keyLength :=
      ((pr_unif_comp (law_apply (K := fun _ => Key P) c) (· = input.1)).trans (pr_string_eq _)).le
    exact (Law.pr_mono _ fun key ⟨p, same⟩ => ⟨p.1, congrArg Prod.fst same⟩).trans
      ((pr_some_challenge guess).trans_eq (by rw [mul_one]))
  case probes =>
    -- Only a query that is not mixed reads the final hash, and it reads one value.
    intro H ψ
    unfold staged play
    simp only [S.hard_uses S.final S.separate.1 ω, S.other_uses S.final S.separate.2.1 ω', Region.read_write]
    refine probes_elim _ fun a => probes_elim _ fun b => (observer ..).probes S.final H _
      (fun ct => ((a.decaps (ct ∘ inl)).2, (b.decaps (ct ∘ inr)).2, S.aux (a.pk ⧺ b.pk) ct)) fun ct F F' same => ?_
    simp only [stagedAnswer, honestAnswer, same]
  have distinct := pr_not_injective (ι := Fin J) (α := Key P)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at distinct
  rw [Law.ex_comm] at hidden
  refine hidden.trans <| add_le_add le_rfl <|
    le_trans (Law.pr_mono _ fun key => mt fun injective p p' same => ?_) distinct
  exact Prod.ext (injective (Prod.mk.inj same).1) (Prod.mk.inj same).2

omit [Finite Aux] in
/-- A mixed query never reads `ψ` where it gives a shared key. -/
theorem stagedAnswer_extend (hash ψ) (strings : Fin J → Key P) (a : Run P PK CT J) (b) :
    S.stagedAnswer hash (extend (S.challengeInput a.toView b) strings ψ) a b = S.stagedAnswer hash ψ a b := by
  funext ct opened
  refine if_congr .rfl rfl (if_ctx_congr .rfl (fun _ => rfl) fun answered => ?_)
  cases found : firstMatch a.ct (ct ∘ inl) with
  | none => rfl
  | some c =>
    refine congrArg (_ ⧺ ·) (extend_apply' strings ψ _ fun ⟨c', same⟩ => ?_)
    obtain ⟨rfl, rest⟩ := Prod.mk.inj same
    exact answered ⟨c', Prod.ext (of_firstMatch_some found) (Prod.mk.inj rest).1⟩

/-- So with a random function, the shared keys that the first attacker hands out are independent of everything else. -/
theorem ideal_none :
    S.ideal eve ω ω' none = (unif (Fin J → Key P)).ex fun strings => S.ideal eve ω ω' (some strings) := by
  unfold ideal
  rw [Law.ex_comm (unif (Fin J → Key P))]
  refine Law.ex_congr _ fun H => ?_
  unfold staged play
  obtain _ | a := S.hard.run ω H
  · simp only [Option.elim_none, Law.ex_const]
  obtain _ | b := S.other.run ω' H
  · simp only [Option.elim_none, Option.elim_some, Law.ex_const]
  have distinct : Injective (S.challengeInput a.toView b.toView) := fun _ _ same => congrArg Prod.fst same
  rw [Law.ex_comm, ex_extend distinct]
  simp only [Option.elim_some, present, Option.getD_none, Option.getD_some, extend_comp distinct, stagedAnswer_extend]

end EitherKEM.Combiner.Hybrid
