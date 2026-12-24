import EKEM.ChosenCiphertexts.Games.Advance
import EKEM.Hashing.Reading

/-! # Decapsulation that never fails (Step 3)

From here on the keys are fixed, and the random choices are the pages of the hash function and the draws. Ideal
decapsulation accepts the encapsulation of any message, whether or not it is a candidate, and so needs no secret key. It
differs from the real one only on pages with bad coins. These are as hard to find as a few random points: a world in
which all bad coins have been replaced by good ones does not depend on where they were. -/

noncomputable section
namespace EKEM

attribute [local irreducible] first

/-- Honest keys with distinct identifiers. -/
structure Keys (U : ℕ) where
  base : Hash
  sk : Fin U → SecretKey
  honest : ∀ i, (sk i).pk.Honest base
  distinct : Function.Injective fun i => keyId base (sk i).pk

theorem pr_not_allDistinct : (unif (Pair → Page)).pr (fun T => ¬ ∀ id, DistinctTags T id) ≤ 1 / 2 ^ 336 := by
  simp only [not_forall]
  refine (Law.pr_exists_le_card_mul_const _ pr_not_distinctTags).trans_eq ?_
  rw [Chunk.card, mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul]

namespace Keys
variable {U Q : ℕ} (k : Keys U) (A : Attacker Q) (b : Bool)

abbrev pair (i : Fin U) (K : Message) : Pair := (k.sk i).pk.pair k.base K

abbrev encrypt (i : Fin U) (K : Message) (P : Page) : Option (List Bool) := (k.sk i).pk.encryptOn k.base K P

/-- The answer to a challenge, from its draw and its page. -/
def challenge (i : Fin U) (d : Draw) (P : Page) : Option (List Bool) :=
  (k.encrypt i d.1 P).map fun ct => ct ++ (if b then (k.sk i).pk.keyOn k.base P ct else d.2).toList

/-- Decapsulation accepts the encapsulation of a message that it finds, unless that is the message of a challenge. -/
def decaps (finds : Fin U → List Bool → Message → Prop) (message : Index U → Message) (T : Pair → Page) (s : Record)
    (i : Fin U) (ct : List Bool) : Option (List Bool) :=
  solution fun key => ∃ K, (∀ j, s.Used (i, j) → message (i, j) ≠ K) ∧ k.encrypt i K (T (k.pair i K)) = some ct ∧
    finds i ct K ∧ ((k.sk i).pk.keyOn k.base (T (k.pair i K)) ct).toList = key

def game (finds : Fin U → List Bool → Message → Prop) (d : Index U → Draw) (T : Pair → Page) : World :=
  gameWorld (fun _ => withPages k.base T) (fun c => k.challenge b c.1 (d c) (T (k.pair c.1 (d c).1)))
    (k.decaps finds (fun c => (d c).1) T)

/-- Ideal decapsulation finds every message. -/
def always : Fin U → List Bool → Message → Prop := fun _ _ _ => True

variable {T : Pair → Page} (d : Index U → Draw)

theorem drawnGame_eq (distinct : ∀ id, DistinctTags T id) :
    drawnGame (withPages k.base T) k.sk b d = k.game b (fun i => (k.sk i).Finds) d T := by
  refine congrArg₂ (gameWorld _) (funext fun c => ?_) (funext₃ fun s i ct => ?_)
  · simp only [(k.honest _).encrypt_eq, sharedKey_withPages, challenge, apply_ite Chunk.toList]
  have unique {K K'} (h : k.encrypt i K (T (k.pair i K)) = some ct) (h' : k.encrypt i K' (T (k.pair i K')) = some ct) :
      K = K' := (distinct _).message_eq (((k.honest i).headOf_eq h).trans ((k.honest i).headOf_eq h').symm)
  have self (o : Option (List Bool)) : o = solution fun x => o = some x := by
    obtain _ | y := o
    · exact (solution_eq_none.2 nofun).symm
    · exact (solution_eq_some (P := fun x => some y = some x) rfl fun _ h => (Option.some.inj h).symm).symm
  refine (self _).trans (congrArg solution (funext fun key => propext ?_))
  rw [Option.ite_none_left_eq_some, decaps_eq_some (k.honest i) (distinct _)]
  simp only [Returned, (k.honest i).encrypt_eq]
  constructor
  · rintro ⟨fresh, K, finds, eq, rest⟩
    exact ⟨K, fun j used same => fresh ⟨j, used, same ▸ eq⟩, eq, finds, rest⟩
  · rintro ⟨K, fresh, eq, finds, rest⟩
    exact ⟨fun ⟨j, used, eq'⟩ => fresh j used (unique eq' eq), K, finds, eq, rest⟩

/-- The coins are good for every key. -/
def Good (c : Coins) : Prop := ∀ i, (k.sk i).Decrypts k.base c

def withCoins (T : Pair → Page) (c : Pair → Coins) (p : Pair) : Page := (c p, (T p).2)

/-- A query reads the coins of only one pair, which does not depend on the coins. If they are good, real and ideal
decapsulation agree. -/
theorem exists_pair_read (distinct : ∀ id, DistinctTags T id) (s : Record) (kind : Option Query) (x : List Bool) :
    ∃ p, ∀ (c c' : Pair → Coins) (finds : Fin U → List Bool → Message → Prop), c p = c' p → k.Good (c' p) →
      (∀ i ct K, (k.sk i).Finds ct K → finds i ct K) →
      (k.game b finds d (withCoins T c)).response s kind x =
        (k.game b always d (withCoins T c')).response s kind x := by
  rcases kind with _ | _ | _
  · exact ⟨pairAt x, fun c c' _ same _ _ =>
      gameWorld_response (fun _ => withPages_congr _ (by rw [withCoins, same, withCoins])) nofun nofun⟩
  · refine ⟨(s.asked U x).elim default fun e => k.pair e.1 (d e).1, fun c c' _ same _ _ =>
      gameWorld_response nofun (fun _ e asked => ?_) nofun⟩
    rw [asked, Option.elim_some] at same
    rw [withCoins, same, withCoins]
  by_cases h : keyIndex x < U
  swap; · exact ⟨default, fun _ _ _ _ _ _ => gameWorld_response nofun nofun fun _ i hi => absurd (hi ▸ i.2) h⟩
  obtain ⟨id, split⟩ : ∃ id, ∀ K, (id, (k.pair ⟨_, h⟩ K).2) = k.pair ⟨_, h⟩ K := ⟨_, PublicKey.pair_eq _ _⟩
  refine ⟨(id, Function.invFun (fun m => (T (id, m)).tag.1) (headOf (x.drop 32))), fun c c' finds same good more =>
    gameWorld_response nofun nofun fun _ i hi => ?_⟩
  obtain rfl : i = ⟨_, h⟩ := Fin.ext hi
  refine congrArg solution (funext fun key => propext (exists_congr fun K => and_congr_right fun _ => ?_))
  by_cases head : (T (k.pair ⟨_, h⟩ K)).tag.1 = headOf (x.drop 32)
  · have pair : (id, Function.invFun (fun m => (T (id, m)).tag.1) (headOf (x.drop 32))) = k.pair ⟨_, h⟩ K := by
      have := Function.leftInverse_invFun (distinct id) (k.pair ⟨_, h⟩ K).2
      simp only [split, head] at this
      rw [this, split]
    rw [pair] at same good
    rw [withCoins, same, ← withCoins]
    have decrypts : (k.sk ⟨_, h⟩).Decrypts k.base (withCoins T c' (k.pair ⟨_, h⟩ K)).coins := by
      simpa only [withCoins, Page.coins] using good ⟨_, h⟩
    exact and_congr_right fun eq => and_congr_left' (iff_true_intro (more _ _ _ (decrypts.finds (k.honest _) eq)))
  · have never (c) (eq : k.encrypt ⟨_, h⟩ K (withCoins T c (k.pair ⟨_, h⟩ K)) = some (x.drop 32)) : False :=
      head (by simpa only [withCoins, Page.tag] using (k.honest ⟨_, h⟩).headOf_eq eq)
    exact iff_of_false (fun eq => never c eq.1) fun eq => never c' eq.1

open Classical in
/-- A uniform value may be obtained by drawing one and, if it is good, replacing it by another good one. -/
theorem ex_replace_good (φ : (Pair → Coins) → ℝ) : (unif (Pair → Coins)).ex φ =
    (((unif Coins).cond k.Good).iid Pair).ex fun good => (unif (Pair → Coins)).ex fun c =>
      φ fun p => if k.Good (c p) then good p else c p := by
  have one : ((unif Coins).cond k.Good).bind (fun g => (unif Coins).map fun c => if k.Good c then g else c) = unif _ :=
    Law.ext' fun ψ => by
      have split (g c) : ψ (if k.Good c then g else c) =
          (if k.Good c then ψ g else 0) + if k.Good c then 0 else ψ c := by
        split_ifs <;> simp
      simp only [Law.ex_bind, Law.ex_map, split, Law.ex_add, Law.ex_ite, Law.ex_const, mul_zero, add_zero,
        Law.ex_const_mul, Law.pr_mul_ex_cond]
      simp only [← Law.ex_add, ← split, ite_self]
  conv_lhs => rw [unif_fun, ← one, Law.iid, Law.pi_bind]
  simp only [Law.pi_map, Law.ex_bind, Law.ex_map, unif_fun Pair]

theorem close_ideal_of_distinct (distinct : ∀ id, DistinctTags T id) {l : ℝ} (hl : 0 < l) :
    |(unif (Pair → Coins)).ex (fun c => A.prob (drawnGame (withPages k.base (withCoins T c)) k.sk b d)) -
      (unif (Pair → Coins)).ex fun c => A.prob (k.game b always d (withCoins T c))| ≤
        Q * (l + 4 * (1 + 1 / l) * (unif Coins).pr (¬ k.Good ·)) := by
  choose read reads using k.exists_pair_read b d distinct
  simp only [fun c => k.drawnGame_eq b d (T := withCoins T c) distinct]
  rw [k.ex_replace_good, k.ex_replace_good fun c => A.prob (k.game b always d (withCoins T c)), ← Law.ex_sub]
  refine (Law.abs_ex_le ..).trans (Law.ex_le_const_support _ fun good mem => ?_)
  refine A.close _ (fun _ => k.game b always d (withCoins T good)) (fun c s kind x => ¬ k.Good (c (read s kind x)))
    (fun c _ => ?_) (A.ex_weight_le _ fun s kind x =>
      (pr_unif_comp (law_apply (K := fun _ => Coins) _) (¬ k.Good ·)).le) hl
  have isGood {p} (h : ¬¬ k.Good (c p)) : k.Good (good p) :=
    ((Law.mem_support_cond (pr_unif_pos ⟨_, not_not.1 h⟩)).1 (Law.mem_support_pi.1 mem p)).2
  exact ⟨fun s kind x h => reads s kind x _ _ _ (ite_eq_left (not_not.1 h)) (isGood h) fun _ _ _ => id,
    fun s kind x h => reads s kind x _ _ _ (ite_eq_left (not_not.1 h)) (isGood h) fun _ _ _ _ => trivial⟩

/-- The real game is close to the one with ideal decapsulation. -/
theorem close_ideal {l : ℝ} (hl : 0 < l) :
    |(unif (Pair → Page)).ex (fun T => A.prob (drawnGame (withPages k.base T) k.sk b d)) -
      (unif (Pair → Page)).ex fun T => A.prob (k.game b always d T)| ≤
        Q * (l + 4 * (1 + 1 / l) * (unif Coins).pr (¬ k.Good ·)) + 1 / 2 ^ 336 := by
  have coins := ex_redraw (fun (T : Pair → Page) p => (T p).coins) withCoins (fun _ _ => rfl) fun _ _ => rfl
  have := (unif Coins).pr_nonneg (¬ k.Good ·)
  rw [coins, coins fun T => A.prob (k.game b always d T)]
  exact (abs_ex_sub_le_add_pr _ (fun _ => ex_mem_unit _ fun _ => A.prob_mem _)
    (fun _ => ex_mem_unit _ fun _ => A.prob_mem _)
    (by positivity) fun T h => k.close_ideal_of_distinct A b d h hl).trans (add_le_add le_rfl pr_not_allDistinct)

end Keys

end EKEM
