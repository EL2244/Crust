import LearningDnf.Background.Chance
import LearningDnf.Labels.Defs
import LearningDnf.LookupGenerator

/-! # From OR to XOR (Sections 2 and 8.2)

One term of a hard formula is the key of a weak cipher. The sender publishes a point, and the message if the formula is
true there and the opposite bit otherwise. The label hides the message from everyone else. The receiver can read it only
if her term happens to hold, but then she is never wrong.

So the sender repeats the bit, with a new formula in each round, and sends zeros once it has been read. At most one round
then contributes, and the message is the XOR over all rounds of "her term holds and the published bit is 1". -/

noncomputable section
namespace LearningDnf
open Pke Filter Finset Chance

namespace OneTerm
variable {m L J : ℕ} (d : Draw m L) {A : Type}

/-! ## The cipher

Many bits are sent in parallel, one for each address in A. -/

/-- The coins of one round: a formula with its term, and a point for each address. -/
abbrev Round (A : Type) : Type := d.Ω × (A → d.Ξ)

/-- What is published in one round: a point and a bit for each address. -/
abbrev Published (m : ℕ) (A : Type) : Type := (A → V (2 ^ m)) × (A → F2)

def publish (μ : A → F2) (r : Round d A) : Published m A :=
  (fun a => d.point r.1 (r.2 a), (fun a => d.f r.1 (d.point r.1 (r.2 a))) + (μ + 1))

/-- The receiver's term holds at the point of the address a. -/
abbrev GetsThrough (r : Round d A) (a : A) : Prop := termValue (d.term r.1) (d.point r.1 (r.2 a)) = 1

/-- The sender repeats each bit until it gets through, and sends zeros afterwards. -/
def send : {J : ℕ} → (A → F2) → (Fin J → Round d A) → Fin J → Published m A
  | 0, _, _ => nofun
  | _ + 1, μ, r => Fin.cons (publish d μ (r 0)) (send (fun a => if GetsThrough d (r 0) a then 0 else μ a) (Fin.tail r))

/-- The receiver knows only the terms, and adds up the published bits at which they hold. -/
def read (terms : Fin J → Fin (4 * m) → Name (2 ^ m)) (z : Fin J → Published m A) (a : A) : F2 :=
  ∑ j, (z j).2 a * termValue (terms j) ((z j).1 a)

/-- What she reads when μ is sent. -/
abbrev received (μ : A → F2) (r : Fin J → Round d A) : A → F2 := read (fun j => d.term (r j).1) (send d μ r)

/-! ## The receiver reads the message, and nobody else does -/

/-- The term never errs: where it holds the label is 1, and the published bit is the message. -/
theorem read_one_round (μ : A → F2) (r : Round d A) (a : A) :
    (publish d μ r).2 a * termValue (d.term r.1) ((publish d μ r).1 a) = if GetsThrough d r a then μ a else 0 :=
  (by decide : ∀ label term μ : F2, (term = 1 → label = 1) → (label + (μ + 1)) * term = if term = 1 then μ else 0)
    _ _ (μ a) (d.never_errs r.1 (d.point r.1 (r.2 a)))

/-- **The OR is an XOR** (equation 2.1). Only the first round that gets through contributes to the sum. -/
theorem read_send (μ : A → F2) (r : Fin J → Round d A) (a : A) :
    received d μ r a = if ∀ j, ¬GetsThrough d (r j) a then 0 else μ a := by
  induction J generalizing μ with
  | zero => simp [received, read]
  | succ J ih =>
    rw [received, read, Fin.sum_univ_succ]
    simp only [send, Fin.cons_zero, Fin.cons_succ, read_one_round, Fin.forall_fin_succ]
    refine (congrArg (_ + ·) (ih _ (Fin.tail r))).trans ?_
    by_cases first : GetsThrough d (r 0) a
    · rw [ite_eq_left first, ite_eq_left first, ite_self, add_zero, ite_eq_right fun h => h.1 first]
    · rw [ite_eq_right first, ite_eq_right first, zero_add]
      exact if_congr (and_iff_right first).symm rfl rfl

variable [Fintype A]

/-- A round gets through with probability 1/(32N), so 32 N k rounds all fail with probability at most 2^-k. -/
theorem rarely_lost (k : ℕ) (a : A) :
    ((unif (Fin (32 * 2 ^ m * k) → Round d A)).pr fun r => ∀ j, ¬GetsThrough d (r j) a) ≤ 1 / 2 ^ k := by
  have often : 1 / 4 * (1 / (8 * 2 ^ m)) ≤ (unif (Round d A)).pr fun r => GetsThrough d r a := by
    refine ((le_div_iff₀ (by positivity)).1
      (d.often_good.trans (Law.pr_ge_le _ (fun _ => Law.pr_nonneg _ _) (by positivity)))).trans_eq ?_
    rw [pr_unif_prod]
    exact ex_congr _ fun ω => congrArg (Law.pr · _) (law_comp (law_apply (K := fun _ : A => d.Ξ) a) (d.point ω)).symm
  rw [pr_unif_forall fun r => ¬GetsThrough d r a, Law.pr_not, Fintype.card_fin]
  refine missed_le (Law.pr_le_one _ _) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left often (Nat.cast_nonneg _)))
  push_cast
  field_simp
  ring

/-- The labels of each new formula hide whatever is sent in its round, even though that depends on the earlier terms. -/
theorem send_hides (few : Fintype.card A ≤ 2 ^ L) (J : ℕ) :
    ∃ noise : Law (Fin J → Published m A), ∀ μ, law (send d μ) ≈[2 ^ L, J * (1 / 2 ^ L)] noise := by
  let noise₁ : Law (Published m A) := law fun p : Round d A × (A → F2) => (fun a => d.point p.1.1 (p.1.2 a), p.2)
  have one_round (μ : A → F2) : law (publish d μ) ≈[2 ^ L, 1 / 2 ^ L] noise₁ := by
    have := Indist.map_shift (d.random A few) (f := fun z => (z.1, z.2 + (μ + 1))) (by fun_prop)
    exact (congrArg (Indist _ _ _) (law_comp_snd (fun _ => law_add_right (μ + 1)) _)).mp this
  induction J with
  | zero =>
    exact ⟨law (send d 0), fun μ => (Indist.of_eq (law_congr fun _ => funext nofun)).mono le_rfl (by simp)⟩
  | succ J ih =>
    obtain ⟨noise, later⟩ := ih
    refine ⟨(noise₁.prod noise).map fun p => Fin.cons p.1 p.2, fun μ => ?_⟩
    have := (Indist.pair (unif (Round d A)) (one_round μ)
      fun r => later fun a => if GetsThrough d r a then 0 else μ a).map_proj
      (f := fun p => (Fin.cons p.1 p.2 : Fin (J + 1) → Published m A)) (by fun_prop)
    rw [law_finCons]
    simp only [send, Fin.cons_zero, Fin.tail_cons]
    exact this.mono le_rfl (by push_cast; linarith)

/-! ## The generator -/

/-- Send a uniform message. What the receiver reads looks uniform to everyone who sees the published data. -/
theorem read_looks_random (few : Fintype.card A ≤ 2 ^ L) {k : ℕ} (rounds : J = 32 * 2 ^ m * k) :
    PseudorandomGiven (2 ^ L) (Fintype.card A * (1 / 2 ^ k) + (J * (1 / 2 ^ L) + J * (1 / 2 ^ L)))
      (fun p : (A → F2) × (Fin J → Round d A) => send d p.1 p.2) fun p => received d p.1 p.2 := by
  have correct (μ : A → F2) : Close (Fintype.card A * (1 / 2 ^ k))
      (law fun r : Fin J → Round d A => (send d μ r, received d μ r))
      (law fun r : Fin J → Round d A => (send d μ r, μ)) := by
    subst rounds
    refine close_of_agree (Law.pr_exists_le_card_mul_const _ (rarely_lost d k)) fun r ok => Prod.ext rfl ?_
    exact funext fun a => (read_send d μ r a).trans (ite_eq_right fun h => ok ⟨a, h⟩)
  obtain ⟨noise, hides⟩ := send_hides d few J
  exact pseudorandomGiven_of_hidden (enc := send d) (dec := received d) hides correct

/-- The receiver's sum is a sum of products of lookups. The pointers are the names in her terms. In each product one factor
is the published bit, and the others look up a name among the values of all literals at the published point. -/
def generator {ℓ k : ℕ} (level : ℓ ≤ L) (few : Fintype.card A ≤ 2 ^ L) (rounds : J = 32 * 2 ^ m * k)
    (small : Fintype.card A * (1 / 2 ^ k) + (J * (1 / 2 ^ L) + J * (1 / 2 ^ L)) ≤ (1 / 2 ^ ℓ : ℝ)) :
    LookupGenerator A (Fin J) (Option (Fin (4 * m))) (Name (2 ^ m)) ℓ :=
  let tables (z : Fin J → Published m A) (a : A) (j : Fin J) (i : Option (Fin (4 * m))) (name : Name (2 ^ m)) : F2 :=
    i.elim ((z j).2 a) fun _ => name.value ((z j).1 a)
  { Ω := .of ((A → F2) × (Fin J → Round d A))
    pointer := fun p j i => i.elim (none, 0) (d.term (p.2 j).1)
    table := fun p => tables (send d p.1 p.2)
    random := by
      have shift : IsShift tables := .pi fun a => .pi fun j => .pi fun i => .pi fun name => by
        cases i
        · exact IsProj.isShift (f := fun z : Fin J → Published m A => (z j).2 a) (by fun_prop)
        · exact (IsProj.isShift (f := fun z : Fin J → Published m A => name.1.elim 0 ((z j).1 a)) (by fun_prop)).add_const _
      have := (Indist.map_shift (read_looks_random d few rounds) ((shift.comp IsShift.id.fst).prodMk IsShift.id.snd)).mono
        (Nat.pow_le_pow_right two_pos level) small
      simp only [Fintype.prod_option]
      exact this }

/-- With N = 2^m and level ℓ, about 64 N ℓ rounds are enough. -/
theorem hasLookupGenerator (d : Draw m L) {b ℓ : ℕ} (pos : 0 < m) (factors : 4 * m + 1 ≤ b) (rounds : 32 * (2 * ℓ + 1) ≤ 2 ^ m)
    (level : b + ℓ + 2 ≤ L) : HasLookupGenerator ℓ b b ℓ := by
  have square : 2 ^ m * 2 ^ m ≤ 2 ^ b := pow_add 2 m m ▸ Nat.pow_le_pow_right two_pos (by omega)
  have products : 32 * 2 ^ m * (2 * ℓ + 1) ≤ 2 ^ b := by nlinarith
  have addresses : Fintype.card (V ℓ) = 2 ^ ℓ := by simp
  have lost : (Fintype.card (V ℓ) : ℝ) * (1 / 2 ^ (2 * ℓ + 1)) = 1 / 2 ^ ℓ / 2 := by
    rw [addresses, two_mul, pow_succ, pow_add]
    push_cast
    field_simp
  have seen : ((32 * 2 ^ m * (2 * ℓ + 1) : ℕ) : ℝ) * (1 / 2 ^ L) ≤ 1 / 2 ^ ℓ / 4 := by
    rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ ℓ * 4) products).trans
      (le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_right two_pos level))
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  exact (generator d (A := V ℓ) (ℓ := ℓ) (k := 2 * ℓ + 1) (by omega)
    (addresses.trans_le (Nat.pow_le_pow_right two_pos (by omega))) rfl (by linarith)).resize
    le_rfl (by simpa using products) (by simpa using factors) (by simp; nlinarith) le_rfl

end OneTerm

/-- **Lemma 8.3.** Draws give lookup generators at almost the same level. -/
theorem generators_of_draws {γ γ' : ℝ} (h : Draws γ') (one_lt : 1 < γ) (γ_lt : γ < γ') : LookupGenerators γ := by
  have quarter : LowExp (fun b => (b - 1) / 4) 1 := by growth
  have ℓ := upExp_floor_rpow (β := γ) (by linarith)
  have L := (lowExp_floor_rpow (β := γ') (by linarith)).comp quarter (by linarith) one_pos
  have rounds : UpExp (fun b => 32 * (2 * ⌊(b : ℝ) ^ γ⌋₊ + 1)) γ := ((ℓ.const_mul 2).add_const (by linarith) 1).const_mul 32
  have level : UpExp (fun b => b + ⌊(b : ℝ) ^ γ⌋₊ + 2) γ := ((UpExp.id.mono one_lt.le).add ℓ).add_const (by linarith) 2
  filter_upwards [(quarter.tendsto one_pos).eventually h, eventually_ge_atTop 5, rounds.eventually_le_two_pow quarter one_pos,
    level.eventually_le L (by linarith)] with b draw five rounds level
  exact OneTerm.hasLookupGenerator draw.some (by omega) (by omega) rounds level

end LearningDnf
