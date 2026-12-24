import BackdooredHashes.Statements
import BackdooredHashes.LowerBound.Parity
import Shared.Cryptography.Ideal.Indifferentiability

/-!
# The halving attack

Proposition 10.1. Two backdoor queries reveal the parity of the XOR on any set. The distinguisher asks for the parities
on `r` large sets, picks one, and halves it `k` times, choosing each half only after the simulator has committed to its
parity. It then checks the last claim with construction queries. If the first claim was wrong, then some sequence of
halves leads to a wrong last claim.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Finset Function

variable {N m : ℕ}

theorem idealWorld_le_one (S : BackdoorSimulator N m) (D : Distinguisher N m) : idealWorld S D ≤ 1 :=
  D.ex_le_const fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-- If `D` always accepts in the real world, then its advantage is the probability that it rejects in the ideal one. -/
theorem advantage_of_realWorld_eq_one (S : BackdoorSimulator N m) {D : Distinguisher N m} (h : realWorld D = 1) :
    advantage S D = 1 - idealWorld S D := by
  rw [advantage, h, abs_of_nonneg (sub_nonneg.2 (idealWorld_le_one S D))]

namespace LowerBound

/-! ## Sets of inputs -/

/-- One half of a set. -/
def half (A : Finset (Fin N)) : Finset (Fin N) := (exists_subset_card_eq (Nat.div_le_self A.card 2)).choose

theorem half_spec (A : Finset (Fin N)) : half A ⊆ A ∧ (half A).card = A.card / 2 :=
  (exists_subset_card_eq (Nat.div_le_self A.card 2)).choose_spec

theorem exists_disjoint_sets {r L : ℕ} (room : r * L ≤ N) :
    ∃ A : Fin r → Finset (Fin N), Pairwise (Disjoint on A) ∧ ∀ i, (A i).card = L := by
  obtain ⟨e⟩ : Nonempty (Fin r × Fin L ↪ Fin N) := Embedding.nonempty_of_card_le (by simpa using room)
  refine ⟨fun i => univ.image fun t => e (i, t), fun i j ne => ?_, fun i => ?_⟩
  · simp [onFun, disjoint_left, e.injective.eq_iff, ne.symm]
  · rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj (e.injective h)).2, card_univ, Fintype.card_fin]

/-! ## The distinguisher -/

variable [NeZero m]

/-- Ask both backdoors for the parity on `A`, and add their answers. -/
def askParity (A : Finset (Fin N)) : QueryAlg (Query N m) (List Bit) Bit :=
  .ask (.backdoor 0 1 fun h _ => parity h A) fun u =>
    .ask (.backdoor 1 1 fun h _ => parity h A) fun w => .ret (u.sum + w.sum)

/-- Step 1: ask for the parities on `r` sets. -/
def askParities : ∀ {r : ℕ}, (Fin r → Finset (Fin N)) → QueryAlg (Query N m) (List Bit) (Fin r → Bit)
  | 0, _ => .ret Fin.elim0
  | _ + 1, A => (askParity (A 0)).bind fun claim => (askParities fun i => A i.succ).map (Fin.cons claim)

/-- Step 3: check a claimed parity with construction queries. -/
def check : List (Fin N) → Bit → Test N m
  | [], claim => .ret (claim = 0)
  | a :: rest, claim => .ask (.inl a) fun answer => check rest (claim - answer.elim (· 0) fun _ => (0 : Bit))

/-- Step 2: ask for the parity on one half of `A`, and only then look at the next coin to see which half to keep. -/
def descend : ∀ {k : ℕ}, (Fin k → Bool) → Finset (Fin N) → Bit → Test N m
  | 0, _, A, claim => check A.toList claim
  | _ + 1, coins, A, claim => (askParity (half A)).onRight.bind fun first =>
    if coins 0 then descend (Fin.tail coins) (half A) first else descend (Fin.tail coins) (A \ half A) (claim - first)

variable {r k p : ℕ}

/-- The whole attack, when it picks set number `i` and the halves given by `coins`. -/
def halvingTest (A : Fin r → Finset (Fin N)) (i : Fin r) (coins : Fin k → Bool) : Test N m :=
  (askParities A).onRight.bind fun claims => descend coins (A i) (claims i)

/-- The distinguisher of Proposition 10.1 makes these choices at random. -/
def halving [NeZero r] (A : Fin r → Finset (Fin N)) (k : ℕ) : Distinguisher N m :=
  (unif (Fin r)).bind fun i => (unif (Fin k → Bool)).map (halvingTest A i)

/-! ## Its queries -/

theorem asksOnly_check (points : List (Fin N)) (claim : Bit) :
    AsksOnly (check points claim : Test N m) points.length 0 := by
  induction points generalizing claim with
  | nil => exact .ret
  | cons a rest ih => exact .construction fun _ => ih _

theorem asksOnly_descend (coins : Fin k → Bool) {A : Finset (Fin N)} (size : A.card = p * 2 ^ k) (claim : Bit) :
    AsksOnly (descend coins A claim : Test N m) p (2 * k) := by
  induction k generalizing A claim with
  | zero => simpa [descend, size] using asksOnly_check (m := m) A.toList claim
  | succ k ih =>
    obtain ⟨sub, halved⟩ := half_spec A
    have rest := card_sdiff_add_card_eq_card sub
    rw [pow_succ, ← mul_assoc] at size
    refine .backdoor fun _ => .backdoor fun _ => ?_
    simp only [QueryAlg.onRight, QueryAlg.ret_bind]
    split_ifs <;> exact ih _ (by omega) _

theorem asksOnly_askParities {n : ℕ} (A : Fin r → Finset (Fin N)) {α : Type} (f : (Fin r → Bit) → α)
    {next : α → Test N m} (h : ∀ a, AsksOnly (next a) p n) :
    AsksOnly (((askParities A).map f).onRight.bind next) p (n + 2 * r) := by
  induction r with
  | zero => exact h _
  | succ r ih =>
    refine .backdoor fun _ => .backdoor fun _ => ?_
    simp only [QueryAlg.map, QueryAlg.ret_bind, QueryAlg.bind_assoc]
    exact ih _ _

theorem asksOnly_halvingTest {A : Fin r → Finset (Fin N)} {i : Fin r} (size : (A i).card = p * 2 ^ k)
    (coins : Fin k → Bool) : AsksOnly (halvingTest A i coins : Test N m) p (2 * r + 2 * k) := by
  simpa [halvingTest, QueryAlg.map, add_comm] using
    asksOnly_askParities (m := m) A id fun claims => asksOnly_descend coins size (claims i)

/-! ## In the real world, every claim is true -/

section
variable (H : Fin 2 → Table N m)

theorem run_askParity (A : Finset (Fin N)) : (askParity A).run (oracles H) = parity (xorCombiner H) A := by
  simp [askParity, oracles, parity_xorCombiner]

theorem run_askParities (A : Fin r → Finset (Fin N)) (i : Fin r) :
    (askParities A).run (oracles H) i = parity (xorCombiner H) (A i) := by
  induction r with
  | zero => exact i.elim0
  | succ r ih => cases i using Fin.cases <;> simp [askParities, run_askParity, ih]

theorem run_check (h : Table N m) (points : List (Fin N)) :
    (check points (points.map (h · 0)).sum).run (Sum.map h (oracles H)) = true := by
  induction points <;> simp [check, *]

theorem run_descend (coins : Fin k → Bool) (A : Finset (Fin N)) :
    (descend coins A (parity (xorCombiner H) A)).run (Sum.map (xorCombiner H) (oracles H)) = true := by
  induction k generalizing A with
  | zero => rw [descend, parity, ← sum_map_toList, run_check]
  | succ k ih =>
    rw [descend, QueryAlg.run_bind, QueryAlg.run_onRight, run_askParity, ← parity_sdiff _ (half_spec A).1]
    split_ifs <;> exact ih _ _

end

theorem realWorld_halving [NeZero r] (A : Fin r → Finset (Fin N)) (k : ℕ) :
    realWorld (halving A k : Distinguisher N m) = 1 := by
  simp [realWorld, halving, halvingTest, run_askParities, run_descend]

/-! ## In the ideal world, a wrong claim can be traced to its source -/

variable (S : BackdoorSimulator N m) {RO : Table N m}

theorem check_rejects {points : List (Fin N)} {claim : Bit} (wrong : claim ≠ (points.map (RO · 0)).sum) (s : S.State) :
    S.run RO (check points claim) s = false := by
  induction points generalizing claim with
  | nil => exact decide_eq_false wrong
  | cons a rest ih => exact ih fun right => wrong (by rw [List.map_cons, List.sum_cons, ← right]; simp)

/-- If a claim is wrong, then so is the claim about one of the halves, whatever the simulator says. -/
theorem exists_descend_rejects (k : ℕ) {A : Finset (Fin N)} {claim : Bit} (wrong : claim ≠ parity RO A) (s : S.State) :
    ∃ coins : Fin k → Bool, S.run RO (descend coins A claim) s = false := by
  induction k generalizing A claim s with
  | zero => exact ⟨Fin.elim0, check_rejects S (by rwa [sum_map_toList]) s⟩
  | succ k ih =>
    simp only [descend, S.run_onRight_bind]
    obtain ⟨first, s'⟩ := (S.wrap (askParity (half A)) s).run RO
    by_cases right : first = parity RO (half A)
    · have second : claim - first ≠ parity RO (A \ half A) := by
        rwa [parity_sdiff _ (half_spec A).1, right, Ne, sub_left_inj]
      obtain ⟨coins, rejects⟩ := ih second s'
      exact ⟨Fin.cons false coins, by simpa using rejects⟩
    · obtain ⟨coins, rejects⟩ := ih right s'
      exact ⟨Fin.cons true coins, by simpa using rejects⟩

variable [NeZero r] {L : ℕ} {A : Fin r → Finset (Fin N)}

/-- For fixed coins `s` of the simulator, the chosen claim is wrong with probability `1 / 4`, and the distinguisher then
picks the halves that expose it with probability `2⁻ᵏ`. -/
theorem le_pr_rejects (hL : 0 < L) (disjoint : Pairwise (Disjoint on A)) (size : ∀ i, (A i).card = L) {s : S.State}
    (few : ∀ RO, 2 * ((S.wrap (askParities A) s).asked RO).length ≤ r * L) (k : ℕ) :
    1 / 2 ^ (k + 2) ≤ (unif (Fin r)).ex fun i => (unif (Table N m)).ex fun RO =>
      (unif (Fin k → Bool)).pr fun coins => ¬S.run RO (halvingTest A i coins) s = true := calc
  (1 : ℝ) / 2 ^ (k + 2) = 1 / 4 * (1 / 2 ^ k) := by rw [pow_add]; field_simp; norm_num
  _ ≤ _ := mul_le_mul_of_nonneg_right (quarter_le_pr_ne_parity hL disjoint size few Prod.fst) (by positivity)
  _ ≤ _ := by
    rw [← Law.ex_mul_const]
    refine Law.ex_mono _ fun i => ?_
    rw [Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun RO => ?_
    split_ifs with wrong
    · obtain ⟨coins, rejects⟩ := exists_descend_rejects S k wrong ((S.wrap (askParities A) s).run RO).2
      refine le_trans (by simp [mass_unif]) (Law.mass_le_pr _ (a := coins) ?_)
      simp [halvingTest, S.run_onRight_bind, rejects]
    · exact (zero_mul _).trans_le (Law.pr_nonneg _ _)

theorem idealWorld_halving_le (hL : 0 < L) (disjoint : Pairwise (Disjoint on A)) (size : ∀ i, (A i).card = L)
    (few : QueriesAtMost S (halving A k) (r * L / 2)) : idealWorld S (halving A k) ≤ 1 - 1 / 2 ^ (k + 2) := by
  have reorder : idealWorld S (halving A k) = S.init.ex fun s => (unif (Fin r)).ex fun i =>
      (unif (Table N m)).ex fun RO => (unif (Fin k → Bool)).pr fun coins => S.run RO (halvingTest A i coins) s = true :=
    (Law.ex_congr _ fun _ => ((Law.ex_comm (unif (Fin k → Bool)) _ _).trans
      (Law.ex_congr _ fun _ => Law.ex_comm _ _ _)).trans (Law.ex_comm _ _ _)).trans (Law.ex_comm (unif (Fin r)) _ _)
  refine reorder.trans_le (S.init.ex_le_const_support fun s hs => ?_)
  have rejects := le_pr_rejects S hL disjoint size (s := s) (k := k) fun RO => by
    have total := few (halvingTest A 0 fun _ : Fin k => true) (by simp [halving]) RO s hs
    rw [halvingTest, S.queries_onRight_bind, le_div_iff₀ two_pos] at total
    norm_cast at total
    omega
  simp only [Law.pr_not, Law.ex_sub, Law.ex_const] at rejects
  linarith

end LowerBound

open LowerBound in
/-- **Proposition 10.1.** -/
theorem halving_attack : HalvingAttack := by
  intro N m r p k hm hr hp room
  have : NeZero m := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  obtain ⟨A, disjoint, size⟩ := exists_disjoint_sets ((mul_assoc r p _).symm.trans_le room)
  refine ⟨halving A k, fun d hd => ?_, realWorld_halving A k, fun S few => ?_⟩
  · obtain ⟨i, coins, rfl⟩ : ∃ i, ∃ coins : Fin k → Bool, halvingTest A i coins = d := by simpa [halving] using hd
    exact asksOnly_halvingTest (size i) coins
  · rw [advantage_of_realWorld_eq_one S (realWorld_halving A k)]
    linarith [idealWorld_halving_le S (k := k) (Nat.mul_pos hp k.two_pow_pos) disjoint size
      (by simpa [mul_assoc] using few)]

end BackdooredHashes
