import ConstantNoise.Simulation.FreshBlocks
import Shared.Probability.Birthday

/-!
# The bad events in which a short string is guessed or repeated

These are the paper's events (a), (b) and (c). All the strings have at least 256 bits.
-/

noncomputable section
namespace ConstantNoise
open Function
variable {U c B Q qD : ℕ} {μ : Law Hash} {A : Attacker U}

/-- The birthday bound. -/
theorem pr_repeated {I : Type} [Fintype I] {l N : ℕ} (few : Fintype.card I ≤ N) (long : 256 ≤ l) :
    ((unif (I → Str l)).pr fun v => ¬ Injective v) ≤ N ^ 2 / 2 ^ 256 := by
  refine pr_not_injective.trans ?_
  rw [card_strings, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  norm_num

/-- A guess rarely hits one of `N` uniform strings. -/
theorem pr_among {I : Type} [Fintype I] {l N : ℕ} (few : Fintype.card I ≤ N) (long : 256 ≤ l) (y : Str l) :
    ((unif (I → Str l)).pr fun v => ∃ i, v i = y) ≤ N / 2 ^ 256 := by
  refine (Law.pr_exists_le_card_mul_const _ fun i =>
    ((pr_unif_comp (law_apply (K := fun _ : I => Str l) i) (· = y)).trans (pr_string_eq y)).le).trans ?_
  rw [mul_one_div]
  gcongr
  norm_num

/-- (c) The salt of a challenge has no influence on the run until the challenge is handed over. -/
theorem premature_is_rare (asks : A.QueriesAtMost Q qD) (x : Fin U → SecretSets) :
    eventChance (c := c) A μ x World.Premature ≤ U * c * qD / 2 ^ 256 := by
  simp only [eventChance, worlds, Law.ex_bind, Law.ex_map]
  refine Law.ex_le_const _ fun seedA => ?_
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun H => ?_
  let J := (Fin U × Fin c) × Salt
  let redraw (a : J) (v : Salt) (drawn : Fin U × Fin c → Drawn) := update drawn a.1 ((v, (drawn a.1).1.2), (drawn a.1).2)
  have keeps (a : J) : Keeps (unif _) (redraw a) := fun φ => by
    have part : _root_.IsPart (fun drawn : Fin U × Fin c → Drawn => (drawn a.1).1.1) fun drawn v => redraw a v drawn :=
      ⟨by simp [redraw], by simp [redraw], by simp [redraw]⟩
    rw [Law.ex_comm]
    exact congrArg (Law.ex · φ) (part.law_eq id)
  refine (Law.ex_mono _ fun drawn => Law.pr_mono _ ?shape).trans ((lucky_try_le
    (fun drawn => World.run ⟨H, x, seedA, drawn⟩ A) keeps
    (tried := fun a _ => Before (· = .challenge a.1.1 a.1.2) fun _ q => ∃ ν ct, q = .decaps ν ct ∧ ct.1 = a.2)
    (lucky := fun a drawn => (drawn a.1).1.1 = a.2) (p := fun _ => 1 / 2 ^ 256) (count := Fintype.card (Fin U × Fin c) * qD)
    (fun _ => by positivity) (fun a v drawn => ?same) (fun a drawn => ?rare) fun drawn history mem s tried => ?few).trans
    (by simp [Law.ex_const, div_eq_mul_inv]))
  case shape => exact fun history ⟨t, h⟩ => ⟨(t, (drawn t).1.1), h, rfl⟩
  case same =>
    unfold World.run World.pk
    refine Strategy.pr_before_congr _ fun earlier q fresh => ?_
    cases q with
    | hash => simp only [simulatedAnswer]
    | decaps => simp only [simulatedAnswer, Setup.matrixOf, World.setup, World.h, World.M, World.pk]
    | challenge ν t =>
      simp only [simulatedAnswer]
      refine dite_congr rfl (fun h => ?_) fun _ => rfl
      have other : (⟨ν, h.1⟩, ⟨t, h.2⟩) ≠ a.1 := fun e => fresh ⟨_, List.mem_cons_self, by rw [← e]⟩
      simp only [World.setup, World.challenge, World.ρ, World.header, World.message, World.M, redraw, update_of_ne other]
  case rare => simpa only [redraw, update_self] using (pr_string_eq a.2).le
  case few =>
    refine (asks.decaps _).card_le mem (fun a q => ∃ ν ct, q = .decaps ν ct ∧ ct.1 = a.2) (·.1) (fun a ha => ?_) ?_
    · obtain ⟨q, mem, _, ν, ct, form⟩ := (tried a ha).mem
      exact ⟨q, mem, ⟨ν, ct, form.1⟩, ν, ct, form⟩
    · rintro a - b - _ ⟨ν, ct, rfl, ha⟩ ⟨ν', ct', e, hb⟩ label
      exact Prod.ext label (by rw [← ha, ← hb, (Query.decaps.inj e).2])

/-- (a) Two keys rarely have the same hash. -/
theorem sameHash_is_rare (random : IsRandom μ B) (x : Fin U → SecretSets) :
    eventChance (c := c) A μ x (fun W _ => ¬ Injective W.h) ≤ U ^ 2 / 2 ^ 256 + U ^ 2 / 2 ^ 256 := by
  have pair (seedA seedA' : Str 256) (ne : seedA ≠ seedA') (x x') :
      (μ.pr fun H => keyHash H (idealKey H seedA x) = keyHash H (idealKey H seedA' x')) ≤ 1 / 2 ^ 256 := by
    have same (pk) (v : Str 256) (H : Hash) (seedA x) : idealKey (H.set (.key pk) v) seedA x = idealKey H seedA x := by
      simp (disch := simp) only [idealKey, idealMatrix, matrixA_eq, Hash.get, Hash.output_set]
    have keeps := Keeps.adaptive (fun pk => random.set (β := Str 256) (random.fits (by simp)) (.key pk))
      (idealKey · seedA x) fun _ _ _ => same ..
    rw [Law.pr_eq, keeps, Law.ex_comm]
    refine Law.ex_le_const _ fun H => le_trans (le_of_eq ?_) (pr_string_eq (keyHash H (idealKey H seedA' x'))).le
    rw [← Law.pr_eq]
    refine Law.pr_congr _ fun v => ?_
    rw [same, same, keyHash_eq, keyHash_eq, keyHash_eq, Hash.get_set, Hash.get,
      Hash.output_set _ _ fun e => ne (congrArg (·.2.1) (Use.key.inj e))]
  simp only [eventChance, worlds, Law.ex_bind, Law.ex_map]
  refine (Law.ex_le_add_pr _ (bad := fun seedA => ¬ Injective seedA) (by positivity)
    (fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _) fun seedA inj => ?_).trans
    (add_le_add le_rfl (pr_repeated (Fintype.card_fin U).le le_rfl))
  refine Law.ex_le_const _ fun drawn => ?_
  calc _ = μ.pr fun H => ¬ Injective (World.h ⟨H, x, seedA, drawn⟩) := by simp only [Law.pr, Law.ex_const]
    _ ≤ μ.pr fun H => ∃ p : {p : Fin U × Fin U // p.1 ≠ p.2},
        keyHash H (idealKey H (seedA p.1.1) (x p.1.1)) = keyHash H (idealKey H (seedA p.1.2) (x p.1.2)) :=
      Law.pr_mono _ fun H => not_imp_comm.1 fun no ν ν' e => not_not.1 fun ne => no ⟨⟨(ν, ν'), ne⟩, e⟩
    _ ≤ _ := Law.pr_exists_le_card_mul_const _ fun p => pair _ _ ((not_not.1 inj).ne p.2) _ _
    _ ≤ _ := by
      rw [mul_one_div]
      gcongr
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp [sq])

/-- (a) Two challenges rarely have the same salt. -/
theorem pr_repeated_salts (x : Fin U → SecretSets) :
    ((worlds c μ x).pr fun W => ¬ Injective fun t => (W.header t).salt) ≤ (U * c : ℕ) ^ 2 / 2 ^ 256 := by
  have salts := law_entries (Fin U × Fin c) (f := fun d : Drawn => d.1.salt)
    ((law_fst fun a : Header => a.1).trans ((law_fst fun salt : Salt => salt).trans law_id))
  refine le_trans (le_of_eq ?_) (pr_repeated (I := Fin U × Fin c) (by simp) le_rfl)
  rw [← pr_unif_comp salts]
  simp only [worlds, pr_eq_ex, Law.ex_bind, Law.ex_map, World.header, Law.ex_const]

/-! ## The secrets that the intermediate game never uses -/

/-- For each key, sk and seed_x. For each challenge, the fresh bits and the string rnd. -/
abbrev Hidden (U c : ℕ) : Type :=
  (Fin U → SecretKey) × (Fin U → Str 512) × (Fin U × Fin c → Str 512) × (Fin U × Fin c → Str 256)

namespace Hidden
variable (s : Hidden U c)

abbrev sk := s.1
abbrev seedx := s.2.1
abbrev z := s.2.2.1
abbrev rnd := s.2.2.2

/-- The input of this use contains one of the secrets. -/
def Contains : Use → Prop
  | .seeds sk => ∃ ν, s.sk ν = sk
  | .set seedx _ => ∃ ν, s.seedx ν = seedx
  | .message _ z => ∃ t, s.z t = z
  | .secret _ rnd _ | .coin _ rnd _ => ∃ t, s.rnd t = rnd
  | _ => False

/-- (a) No secret is repeated. -/
def Distinct : Prop := Injective s.sk ∧ Injective s.seedx ∧ Injective s.z ∧ Injective s.rnd

/-- (b) A hash query contains a secret, or belongs to a string ξ whose encryption would use the rnd of a challenge. -/
def GuessedBy (H : Hash) (q : Query) : Prop :=
  (∃ u : Use, (∃ j, q = .hash u.shake u.input j) ∧ s.Contains u) ∨
    ∃ x, q.chainInput = some x ∧ ∃ t, s.rnd t = (slowParts H x.1).2.2.1

variable [NeZero c]

theorem few_keys : Fintype.card (Fin U) ≤ U * c := by simpa using Nat.le_mul_of_pos_right U (NeZero.pos c)

theorem pr_contains (u : Use) : (unif (Hidden U c)).pr (·.Contains u) ≤ (U * c : ℕ) / 2 ^ 256 := by
  have rnd (y) : (unif (Hidden U c)).pr (∃ t, ·.rnd t = y) ≤ (U * c : ℕ) / 2 ^ 256 := by
    simpa only [pr_unif_prod, Hidden.rnd, Law.ex_const] using pr_among (I := Fin U × Fin c) (N := U * c) (by simp) le_rfl y
  cases u with
  | seeds y => exact (pr_unif_fst _).trans_le (pr_among few_keys (by omega) y)
  | set y =>
    exact ((pr_unif_snd _).trans (pr_unif_fst fun v : Fin U → Str 512 => ∃ ν, v ν = y)).trans_le
      (pr_among few_keys (by omega) y)
  | message _ y =>
    exact ((pr_unif_snd _).trans ((pr_unif_snd _).trans (pr_unif_fst fun v : Fin U × Fin c → Str 512 => ∃ t, v t = y))).trans_le
      (pr_among (by simp) (by omega) y)
  | secret _ y | coin _ y => exact rnd y
  | _ => exact (Law.pr_false _).trans_le (by positivity)

theorem pr_not_distinct : (unif (Hidden U c)).pr (¬ ·.Distinct) ≤ 4 * ((U * c : ℕ) ^ 2 / 2 ^ 256) := by
  have keys := pr_repeated (l := 512) (few_keys (U := U) (c := c)) (by omega)
  have fresh := pr_repeated (I := Fin U × Fin c) (l := 512) (N := U * c) (by simp) (by omega)
  have rnd := pr_repeated (I := Fin U × Fin c) (l := 256) (N := U * c) (by simp) le_rfl
  simp only [Distinct, not_and_or]
  refine ((Law.pr_or_le _ _ _).trans (add_le_add le_rfl ((Law.pr_or_le _ _ _).trans
    (add_le_add le_rfl (Law.pr_or_le _ _ _))))).trans ?_
  simp only [pr_eq_ex, ex_unif_pair, Hidden.sk, Hidden.seedx, Hidden.z, Hidden.rnd, Law.ex_const] at keys fresh rnd ⊢
  linarith

/-- The run does not depend on the secrets, so each hash query is a blind guess. -/
theorem pr_guessed (asks : A.QueriesAtMost Q qD) (W : World U c) :
    ((unif (Hidden U c)).ex fun s => (W.run A).pr fun history => ∃ q ∈ history, s.GuessedBy W.H q) ≤
      Q * (2 * ((U * c : ℕ) / 2 ^ 256)) := by
  have single {X : Type} (P : X → Prop) (E : Hidden U c → X → Prop) (unique : ∀ x y, P x → P y → x = y)
      (rare : ∀ x, (unif _).pr (E · x) ≤ (U * c : ℕ) / 2 ^ 256) :
      ((unif _).pr fun s => ∃ x, P x ∧ E s x) ≤ (U * c : ℕ) / 2 ^ 256 := by
    by_cases some : ∃ x, P x
    · obtain ⟨x, hx⟩ := some
      exact (Law.pr_mono _ fun s ⟨y, hy, h⟩ => unique y x hy hx ▸ h).trans (rare x)
    · exact (Law.pr_eq_zero _ fun s ⟨x, hx, _⟩ => some ⟨x, hx⟩).trans_le (by positivity)
  have one (q) : (unif (Hidden U c)).pr (·.GuessedBy W.H q) ≤ 2 * ((U * c : ℕ) / 2 ^ 256) := by
    rw [two_mul]
    refine (Law.pr_or_le _ _ _).trans (add_le_add (single _ _ ?_ pr_contains)
      (single _ _ (fun x y a b => Option.some.inj (a.symm.trans b)) fun x => pr_contains (.secret 0 _ 0)))
    rintro u v ⟨j, rfl⟩ ⟨j', e⟩
    exact Use.input_injective (Query.hash.inj e).1 (Query.hash.inj e).2.1
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const_support _ fun history mem => ?_)
  obtain ⟨asked, few, all⟩ := (asks.hashes _).few mem
  refine (Law.pr_mono _ fun s ⟨q, mem, guess⟩ => ⟨q, all q mem ?_, guess⟩).trans
    ((Law.pr_exists_mem_le_card_mul _ asked fun q _ => one q).trans (by gcongr))
  exact guess.elim (fun ⟨_, ⟨_, e⟩, _⟩ => ⟨_, _, _, e⟩) fun ⟨_, form, _⟩ => isHash_of_chainInput form

end Hidden
end ConstantNoise
