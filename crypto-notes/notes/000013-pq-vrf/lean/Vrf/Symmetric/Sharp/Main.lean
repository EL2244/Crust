import Vrf.Symmetric.Sharp.Proof.Many
import Vrf.Symmetric.ManyIdeal.Proof.Ascon
import Vrf.Symmetric.Ideal.Main
/-! # Keyed permutations against classical queries -/
noncomputable section
namespace Vrf.Symmetric.Sharp
open Classical Common Vrf.Core Fintype Vrf.Symmetric.Ideal
set_option exponentiation.threshold 600
theorem listing : SharpListing := by
  intro Z G K V RG _ M ν E μ m ε η ok hE hε hη B h u n g g' ⟨b1, b2, b3⟩ hg hl
  rw [funext fun c => (marksL c).2.1] at b1; rw [funext fun c => (marksL c).2.2.1] at b2; rw [funext fun c => (marksL c).2.2.2] at b3
  simpa only [max_eq_left hε.nonneg] using listing_le hE hη hg hl (gap gans gsee _ Select.tuples ok hE (η := 0) hε le_rfl (·.elim) b1 b2 b3)
theorem telling : SharpTelling := by
  intro Z G K V RG _ M ν E μ m ε η ok hE hε hη B h u n ⟨b1, b2, b3⟩
  rw [funext fun c => (marksT c).2.1] at b1; rw [funext fun c => (marksT c).2.2.1] at b2; rw [funext fun c => (marksT c).2.2.2] at b3
  exact (telling_eq hE B).trans_le (gap tans tsee _ Select.tuples ok hE hε (le_trans ENNReal.toReal_nonneg (hη (M.offset 0))) (tsee_le hη) b1 b2 b3)
theorem listingAny : SharpListingAny := by
  intro Z G K V RG _ M ν E m μ r t f ε η ok ap hE hε hη B h u n g g' ⟨b1, b2, b3⟩ hg hl
  rw [funext fun c => (Many.marksL c).2.1] at b1; rw [funext fun c => (Many.marksL c).2.2.1] at b2; rw [funext fun c => (Many.marksL c).2.2.2.1] at b3
  simpa only [max_eq_left (le_trans (by positivity) hε.2.1 : 0 ≤ ε), ← add_mul] using Many.listing_le ok hE hη hg hl
    (Many.gap gans (fun _ _ => ()) _ Select.tuples ok ap hE (η := 0) hε le_rfl (·.elim) b1 b2 b3)
theorem tellingAny : SharpTellingAny := by
  intro Z G K V RG _ M ν E m μ r t f ε η ok ap hE hε hη B h u n ⟨b1, b2, b3⟩
  rw [funext fun c => (Many.marksT c).2.1] at b1; rw [funext fun c => (Many.marksT c).2.2.1] at b2; rw [funext fun c => (Many.marksT c).2.2.2] at b3
  exact (Many.telling_eq ok hE B).trans_le (Many.gap tans Many.tsee _ Select.tuples ok ap hE hε
    (le_trans ENNReal.toReal_nonneg (hη (M.offset 0))) (Many.tsee_le hη) b1 b2 b3)
open AsconVrf
theorem small {r v Q c : ℝ} (r0 : 0 ≤ r) (v0 : 0 ≤ v) (c0 : 0 ≤ c) (hc : c ≤ 262) (hQ : r ≤ Q) (hv : v ≤ Q) (hq : Q ≤ 2 ^ 128) :
    v ^ 2 / 2 ^ 320 ≤ Q / 2 ^ 192 ∧ v ^ 4 / 2 ^ 552 ≤ Q / 2 ^ 168 ∧ v ^ 3 ≤ Q ^ 3 ∧ r * (2 * r + c * v) ≤ Q * 2 ^ 137 := by
  have a4 : v ^ 4 ≤ (2 ^ 128) ^ 3 * Q := by rw [pow_succ]; gcongr; linarith
  have a2 : v ^ 2 ≤ 2 ^ 128 * Q := by rw [sq]; gcongr; linarith
  have : c * v ≤ 262 * 2 ^ 128 := by gcongr; linarith
  exact ⟨by linarith, by linarith, by gcongr, by gcongr <;> linarith⟩
theorem err_le {h u n g g' Q : ℕ} (hn : n ≤ 2 ^ 64) (hQ : h + n + g + g' + 1 ≤ Q) (hu : u + 2 ≤ Q) (hq : Q ≤ 2 ^ 128) :
    idealErr h (u + 2) n g g' ≤ 1.01 * Q / 2 ^ 128 := by
  have hQ' : (h : ℝ) + n + g + g' + 1 ≤ Q := by exact_mod_cast hQ
  have := (Nat.cast_nonneg h : (0 : ℝ) ≤ h); have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g); have := (Nat.cast_nonneg g' : (0 : ℝ) ≤ g')
  obtain ⟨c₁, c₂, -, c₃⟩ := small (r := h + n + 1) (v := (u + 2 : ℕ)) (Q := Q) (c := 1) (by positivity) (by positivity) zero_le_one (by norm_num)
    (by linarith) (by exact_mod_cast hu) (by exact_mod_cast hq)
  have := choose_le hn
  rw [idealErr, rare]; linarith
theorem errAny_le {h u n m g g' Q : ℕ} (hn : n + m ≤ 2 ^ 64) (hQ : h + 2 * (n + m) + g + g' + 1 ≤ Q) (hu : u + m + 1 ≤ Q) (hq : Q ≤ 2 ^ 128) :
    idealErrAny h (u + m + 1) n m g g' ≤ 1.03 * Q / 2 ^ 128 := by
  have hQ' : (h : ℝ) + 2 * (n + m) + g + g' + 1 ≤ Q := by exact_mod_cast hQ
  have := (Nat.cast_nonneg h : (0 : ℝ) ≤ h); have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g); have := (Nat.cast_nonneg g' : (0 : ℝ) ≤ g')
  obtain ⟨c₁, c₂, -, c₃⟩ := small (r := h + n + m + 1) (v := (u + m + 1 : ℕ)) (Q := Q) (c := 262) (by positivity) (by positivity) (by norm_num) le_rfl
    (by linarith) (by exact_mod_cast hu) (by exact_mod_cast hq)
  have := choose_le (n := n) (by omega); have := choose_few (m := m) (by omega)
  rw [idealErrAny, rareAny, rare]; linarith
theorem asconListing : AsconVrf.SharpListing := by
  intro Z Z' V V' X In e E he h₁ h₂ hE B h u n g g' Q b hf p
  refine (and_iff_left_of_imp fun a hn hQ hu hq => a.trans (err_le hn hQ hu hq)).2 ?_
  have m := AsconVrf.marksL (X := X) (e := e) In
  obtain ⟨x, y, z⟩ := bridge In he h₁ h₂ hE (n := n) (W := u + 2)
  rw [funext fun c => (m c).2.1, funext fun c => (m c).2.2.1, funext fun c => (m c).2.2.2.1, funext fun c => (m c).2.2.2.2] at b
  have := listing _ _ _ _ _ (mode X In e) _ E _ _ _ _ (mode_ok In he h₁ h₂) hE x y B h u n g g'
    ⟨fun pk => (b pk).1, fun pk => (b pk).2.1, fun pk => (b pk).2.2.1⟩ (fun pk => (b pk).2.2.2.1) fun pk => (b pk).2.2.2.2
  rw [Mode.meets, show ((card (mode X In e).X : ℕ) : ℝ) = 2 ^ 320 by rw [card_block]; norm_num, load] at this
  refine ((games In _).1 B).trans_le (this.trans ?_)
  have := (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  rw [idealErr]; push_cast; linarith
theorem asconTelling : AsconVrf.SharpTelling := by
  intro Z Z' V V' X In e E he h₁ h₂ hE B h u n Q b hf p
  refine (and_iff_left_of_imp fun a hn hQ hu hq => a.trans (err_le hn hQ hu hq)).2 ?_
  have m := AsconVrf.marksT (X := X) (e := e) In
  obtain ⟨x, y, z⟩ := bridge In he h₁ h₂ hE (n := n) (W := u + 2)
  rw [funext fun c => (m c).2.1, funext fun c => (m c).2.2.1, funext fun c => (m c).2.2.2.1] at b
  have := telling _ _ _ _ _ (mode X In e) _ E _ _ _ _ (mode_ok In he h₁ h₂) hE x y B h u n
    ⟨fun pk => (b pk).1, fun pk => (b pk).2.1, fun pk => (b pk).2.2⟩
  rw [Mode.meets, show ((card (mode X In e).X : ℕ) : ℝ) = 2 ^ 320 by rw [card_block]; norm_num, max_eq_left (by norm_num [load]), load] at this
  refine ((games In _).2 _ _ B).trans_le (this.trans ?_)
  have := (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  rw [idealErr]; push_cast; linarith
theorem any_le {In Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} (h u n m g g' : ℕ) {f : ℝ}
    (hf : f ≤ 1 / 2 ^ 234) : (h + (mode X In e).loaded h u n m) * loadAny + (mode X In e).meets h 0 (n + m) + (rareAny n m (u + m + 1) + m * f) +
      g / card (mode X In e).X + g' * (1 / 2 ^ 128) ≤ idealErrAny h (u + m + 1) n m g g' := by
  have := (Nat.cast_nonneg h : (0 : ℝ) ≤ h); have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); have m0 := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have := mul_le_mul_of_nonneg_left hf m0
  have : 0 ≤ (m : ℝ) * (u + m + 1) := by positivity
  rw [Mode.meets, Mode.loaded, show ((card (mode X In e).X : ℕ) : ℝ) = 2 ^ 320 by rw [card_block]; norm_num, Keys.card_selfKey, loadAny, idealErrAny]
  push_cast; linarith
theorem asconListingAny : ListingAny128 := by
  intro Z Z' V V' X In e E he h₁ h₂ hE m B h u n g g' b hf p
  refine (and_iff_left_of_imp fun a Q hn hQ hu hq => a.trans (errAny_le (Q := Q) hn hQ hu hq)).2 ?_
  let S := ((keyedOn X In e).crowd m).values.guessing; let S' := ((mode X In e).keyed.crowd m).values.guessing
  have k (c) : AsconVrf.onP (S := S) c = Mode.onP (S := S') c ∧ AsconVrf.onH (S := S) c = Mode.onH (S := S') c ∧
      requests (S := S) c = Mode.requests (S := S') c ∧ guesses (S := S) c = Mode.guesses (S := S') c := by
    rcases c with ((((_ | _ | _) | _) | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rw [Classic, funext fun c => (k c).1, funext fun c => (k c).2.1, funext fun c => (k c).2.2.1, funext fun c => (k c).2.2.2] at b
  have := listingAny _ _ _ _ _ (mode X In e) _ E m _ _ _ _ _ _ (mode_ok In he h₁ h₂) (mode_apart In) hE (loadsAny In) (loads In).2 B h u n g g'
    ⟨fun pk => (b pk).1, fun pk => (b pk).2.1, fun pk => (b pk).2.2.1⟩ (fun pk => (b pk).2.2.2.1) fun pk => (b pk).2.2.2.2
  refine ((regenAny (mode X In e).keyed (keygen_eq In) (value_eq In) rfl m _).1 B).trans_le
    (this.trans (.trans ?_ (any_le (In := In) (X := X) (e := e) h u n m g g' hf)))
  linarith [badAny In he h₁ h₂ hE n m (u + m + 1)]
theorem asconTellingAny : AsconVrf.SharpTellingAny := by
  intro Z Z' V V' X In e E he h₁ h₂ hE m B h u n Q b hf p
  refine (and_iff_left_of_imp fun a hn hQ hu hq => a.trans (errAny_le hn hQ hu hq)).2 ?_
  let S := (keyedOn X In e).testedAny m; let S' := (mode X In e).keyed.testedAny m
  have k (c) : AsconVrf.onP (S := S) c = Mode.onP (S := S') c ∧ AsconVrf.onH (S := S) c = Mode.onH (S := S') c ∧
      requests (S := S) c = Mode.requests (S := S') c := by
    rcases c with ((((_ | _ | _) | _) | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl⟩
  rw [funext fun c => (k c).1, funext fun c => (k c).2.1, funext fun c => (k c).2.2] at b
  have := tellingAny _ _ _ _ _ (mode X In e) _ E m _ _ _ _ _ _ (mode_ok In he h₁ h₂) (mode_apart In) hE (loadsAny In) (loads In).2 B h u n
    ⟨fun pk => (b pk).1, fun pk => (b pk).2.1, fun pk => (b pk).2.2⟩
  rw [max_eq_left (by norm_num [loadAny])] at this
  refine ((regenAny (mode X In e).keyed (keygen_eq In) (value_eq In) rfl m _).2 _ _ B).trans_le
    (this.trans (.trans ?_ (any_le (In := In) (X := X) (e := e) h u n m 0 0 hf)))
  simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  linarith [badAny In he h₁ h₂ hE n m (u + m + 1)]
theorem short : SharpShort := by
  intro In Z V E hE M B h u n g g' Q b hg hl hn hQ hu hq
  obtain ⟨ok, x, y, f, r⟩ := Ideal.Main.short In Z V E
  have := listing _ _ _ _ _ M _ E _ _ _ _ ok hE x y B h u n g g' b hg hl
  rw [Mode.meets, show ((card M.X : ℕ) : ℝ) = 2 ^ 320 by rw [show card M.X = _ from card_block]; norm_num, f] at this
  have hQ' : (h : ℝ) + n + g + g' + 1 ≤ Q := by exact_mod_cast hQ
  have := (Nat.cast_nonneg h : (0 : ℝ) ≤ h); have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g); have := (Nat.cast_nonneg g' : (0 : ℝ) ≤ g')
  obtain ⟨c₁, -, c₂, c₃⟩ := small (r := h + n + 1) (v := u + 2) (Q := Q) (c := 1) (by positivity) (by positivity) zero_le_one (by norm_num)
    (by linarith) (by exact_mod_cast hu) (by exact_mod_cast hq)
  linarith [r n (u + 2), choose_le hn]
/-- With no key added at the end, a player within the budget wins for certain, so the premise on loads is needed. -/
theorem needed (Z G K : Type) (V : Z → Type) (RG : G → Type) (M : Mode V RG K) (ν) (E : Env G RG) (x) (ok : M.Ok ν) (hE : Whole E) (h : M.out = 0) :
    M.keyed.listing (M.world ν E) (Witness.invert M x) = 1 ∧ Mode.Spends (Witness.invert M x) 1 2 1 :=
  ⟨(Ideal.Main.unmasked _ _ _ _ _ M ν E x ok hE h).1, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨one_le_two, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
end Vrf.Symmetric.Sharp
