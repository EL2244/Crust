import LossyFunctions.Meter.Classes
import LossyFunctions.Meter.Samplers
import LossyFunctions.Meter.Tools

/-!
# The half-sorted sampler is small

The sort moves the values of a circuit, one at a time, to a second sampler, where each becomes the next label of its
class. The second sampler needs nothing but the histogram. It draws a class uniformly, which costs only a polynomial
factor in the chance of success, and then a label from that class.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

section
variable {Ω V : Type} {e r : ℕ}

/-- An output is a value of the circuit, or a label, which consists of a class and a serial number. -/
abbrev Output (V : Type) (e r : ℕ) : Type := V ⊕ Class e × Str r

/-- A value has all `m` buses, and a label has those of its class. -/
def busesOf (m : ℕ) : Output V e r → ℕ := Sum.elim (fun _ => m) fun l => min m (num l.1.2)

/-- The probabilities of the outputs, when the value `y` has `N y` preimages and the class `c` has `ν c` labels. The
sampler spends one coin on the choice between values and labels, `e + e` on a class and `r` on a preimage. -/
def profile (e r : ℕ) (N : V → ℕ) (ν : Class e → ℕ) (o : Output V e r) : ℝ :=
  (o.elim N fun l => if num l.2 < ν l.1 then roundSize l.1.1 else 0 : ℕ) / 2 ^ (r + e + e + 1)

theorem profile_update [DecidableEq V] (N : V → ℕ) (ν : Class e → ℕ) (y : V) (a : ℕ) :
    profile e r (update N y a) ν = update (profile e r N ν) (.inl y) (a / 2 ^ (r + e + e + 1)) := by
  funext o
  rcases o with z | l
  · by_cases same : z = y <;> simp [profile, same]
  · simp [profile]

/-- The next label of a class is unused, until the class gets one more member. -/
theorem profile_next [DecidableEq V] (N : V → ℕ) {ν : Class e → ℕ} {c : Class e}
    (room : (ν c + 1) * roundSize c.1 ≤ 2 ^ r) :
    profile e r N ν (.inr (c, bin r (ν c))) = 0 ∧ (profile e r N fun c' => (if c = c' then 1 else 0) + ν c') =
      update (profile e r N ν) (.inr (c, bin r (ν c))) (roundSize c.1 / 2 ^ (r + e + e + 1)) := by
  have fits : roundSize c.1 = 0 ∨ num (bin r (ν c)) = ν c := (Nat.eq_zero_or_pos _).imp_right fun pos =>
    num_bin ((Nat.le_mul_of_pos_right _ pos).trans room)
  refine ⟨by rcases fits with h | h <;> simp [profile, h], funext fun o => ?_⟩
  by_cases same : o = .inr (c, bin r (ν c))
  · rcases fits with h | h <;> simp [profile, same, h]
  rw [update_of_ne same]
  rcases o with z | ⟨c', t⟩
  · rfl
  by_cases class_eq : c = c'
  · subst class_eq
    have : num t ≠ ν c := fun h => same (by rw [← h, bin_num])
    simp [profile, show num t < 1 + ν c ↔ num t < ν c by omega]
  · simp [profile, class_eq]

/-- The number of preimages. -/
def preimages [Fintype Ω] [DecidableEq V] (C : Ω → V) (y : V) : ℕ := (Finset.univ.filter fun ω => C ω = y).card

/-- The same, once the values in `S` have been moved away. -/
def unmoved [Fintype Ω] [DecidableEq V] (C : Ω → V) (S : Finset V) (y : V) : ℕ := if y ∈ S then 0 else preimages C y

theorem unmoved_univ [Fintype Ω] [Fintype V] [DecidableEq V] (C : Ω → V) : unmoved C .univ = fun _ => 0 :=
  funext fun y => ite_eq_left (Finset.mem_univ y)

variable [Bits Ω] [Coins Ω] [Fintype Ω]

theorem mass_eq_preimages [DecidableEq V] (C : Ω → V) (y : V) : (law C).mass y = preimages C y / 2 ^ len Ω := by
  rw [Law.mass_def, pr_law, pr_unif, Coins.card_eq]
  simp [preimages]

theorem sum_preimages_le [DecidableEq V] (C : Ω → V) (S : Finset V) : ∑ y ∈ S, preimages C y ≤ 2 ^ len Ω := by
  rw [← Coins.card_eq]
  exact (Finset.sum_card_fiberwise_eq_card_filter _ S C).trans_le (Finset.card_le_univ _)

theorem pr_unif_num_div {a d : ℕ} (pos : 0 < a) (le : (d + 1) * a ≤ 2 ^ r) :
    ((unif (Str r)).pr fun x => num x / a = d) = a / 2 ^ r := by
  have split := (unif (Str r)).pr_or_of_disjoint (E := fun x => num x / a < d) (F := fun x => num x / a = d) (by omega)
  simp only [← Nat.lt_add_one_iff_lt_or_eq] at split
  simp only [Nat.div_lt_iff_lt_mul pos] at split
  rw [pr_num_below le, pr_num_below ((Nat.mul_le_mul_right a d.le_succ).trans le), add_mul, Nat.cast_add, add_div,
    one_mul] at split
  linarith

end

variable [Regime] {m : Scale} {K Ω V : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (Ω i)] [∀ i, Bits (V i)]
  {e r : Index → ℕ}

theorem small_busesOf (hV : Short m V) (he : Poly m e) (hr : Poly m r) :
    SmallNat m fun i (o : Output (V i) (e i) (r i)) => busesOf (m i) o := by
  have label : Small m fun i (o : Output (V i) (e i) (r i)) => o.getRight? :=
    .of_isProj (fun _ j => .inl ⟨.inr j, rfl⟩) (by small) (by small)
  have : SmallNat m fun i (o : Output (V i) (e i) (r i)) =>
      if o.getRight? = none then m i else min (m i) (num (o.getRight?.getD 0).1.2) := by small
  exact this.congr fun i o => by cases o <;> simp [busesOf]

/-- The values that have not been moved. -/
theorem samples_values [∀ i, Coins (Ω i)] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (V i)] (he : Poly m e)
    (C : ∀ i, K i → Ω i → V i) (hC : Small₂ m C) (S : ∀ i, Finset (V i)) (hS : Small m fun i y => y ∈ S i) :
    Samples m fun i k (o : Output (V i) (e i) (len (Ω i))) =>
      (o.elim (unmoved (C i k) (S i)) fun _ => 0 : ℕ) / 2 ^ (len (Ω i) + e i + e i) := by
  unfold unmoved
  refine .of_small
    (fun i k (x : Ω i × Class (e i)) => if C i k x.1 ∉ S i ∧ x.2 = 0 then some (.inl (C i k x.1)) else none)
    (by small) (.of_forall fun i k o => ?_)
  rcases o with y | l
  swap
  · simp
  by_cases moved : y ∈ S i
  · exact (Law.pr_eq_zero _ fun x h => by simp at h; exact h.1.1 (h.2 ▸ moved)).trans (by simp [moved])
  refine (Law.pr_congr _ (F := fun x => C i k x.1 = y ∧ x.2 = 0) fun x => by
    by_cases same : C i k x.1 = y <;> simp [same, moved]).trans ?_
  rw [← unif_prod_unif, Law.pr_prod_and _ _ (fun ω => C i k ω = y) (· = 0), pr_unif_eq]
  refine (congrArg (· * _) (mass_eq_preimages (C i k) y)).trans ?_
  simp [moved, pow_add]
  ring

/-- In each class `c`, the labels from `lo c` up to `hi c`, with `a c` preimages each. -/
theorem samples_labels (hV : Short m V) (few : Poly m fun i => 2 ^ e i) (hr : Poly m r) (lo hi a : ∀ i, Class (e i) → ℕ)
    {B : Index → ℕ} (hB : Exp m B) (bound : ∀* i, ∀ c, lo i c ≤ B i ∧ hi i c ≤ B i ∧ a i c ≤ B i)
    (room : ∀* i, ∀ c, (hi i c - lo i c) * a i c ≤ 2 ^ r i) :
    Sampled m fun i (o : Output (V i) (e i) (r i)) =>
      (o.elim (fun _ => 0) fun l => if lo i l.1 ≤ num l.2 ∧ num l.2 < hi i l.1 then a i l.1 else 0 : ℕ) /
        2 ^ (r i + e i + e i) := by
  have he : Poly m e := few.of_le (.of_forall fun _ => Nat.lt_two_pow_self.le)
  have table {f : ∀ i, Class (e i) → ℕ} (le : ∀* i, ∀ c, f i c ≤ B i) : SmallNat m f :=
    .of_few (by small) ((few.mul few).of_le (by simp)) hB le
  have := table (bound.mono fun _ h c => (h c).1)
  have := table (bound.mono fun _ h c => (h c).2.1)
  have := table (bound.mono fun _ h c => (h c).2.2)
  refine Samples.of_small (fun i _ (x : Str (r i) × Class (e i)) =>
    if 0 < a i x.2 ∧ lo i x.2 + num x.1 / a i x.2 < min (hi i x.2) (2 ^ r i)
    then some (.inr (x.2, bin (r i) (lo i x.2 + num x.1 / a i x.2))) else none) (by small)
    (room.mono fun i room _ o => ?_)
  rcases o with y | ⟨c, t⟩
  · simp
  refine (Law.pr_congr _
    (F := fun x => (0 < a i c ∧ num t < hi i c ∧ lo i c + num x.1 / a i c = num t) ∧ x.2 = c) ?_).trans ?_
  · rintro ⟨x, c'⟩
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, lt_min_iff]
    constructor
    · rintro ⟨⟨pos, lt, fits⟩, rfl, rfl⟩
      simp [num_bin fits, pos, lt]
    · rintro ⟨⟨pos, lt, eq⟩, rfl⟩
      simp [eq, pos, lt, num_lt]
  rw [← unif_prod_unif,
    Law.pr_prod_and _ _ (fun x => 0 < a i c ∧ num t < hi i c ∧ lo i c + num x / a i c = num t) (· = c), pr_unif_eq]
  by_cases used : 0 < a i c ∧ lo i c ≤ num t ∧ num t < hi i c
  · rw [Law.pr_congr _ (F := fun x => num x / a i c = num t - lo i c) fun x => by generalize num x / a i c = d; omega,
      pr_unif_num_div used.1 ((Nat.mul_le_mul_right _ (by omega)).trans (room c))]
    simp [used.2, pow_add]
    ring
  · beta_reduce
    rw [Law.pr_eq_zero _ fun x => by generalize num x / a i c = d; omega, Sum.elim_inr,
      show (if lo i c ≤ num t ∧ num t < hi i c then a i c else 0) = 0 by split_ifs <;> omega]
    simp

theorem roundSize_le {e : ℕ} (k : Str e) : roundSize k ≤ 2 ^ 2 ^ e :=
  (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right Nat.two_pos (num_lt k).le)

/-- **Every stage of the sort has a small sampler.** -/
theorem samples_profile [∀ i, Coins (Ω i)] [∀ i, Fintype (Ω i)] [∀ i, Data (V i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)]
    (few : Poly m fun i => 2 ^ e i) (C : ∀ i, K i → Ω i → V i) (hC : Small₂ m C) (S : ∀ i, Finset (V i))
    (hS : Small m fun i y => y ∈ S i) (ν : ∀ i, Class (e i) → ℕ)
    (hν : ∀* i, ∀ c, ν i c ≤ Fintype.card (V i) ∧ ν i c * roundSize c.1 ≤ 2 ^ len (Ω i)) :
    Samples m fun i k => profile (e i) (len (Ω i)) (unmoved (C i k) (S i)) (ν i) := by
  have labels := samples_labels hC.cod few hC.dom.right.poly (fun _ _ => 0) ν (fun _ c => roundSize c.1)
    (hC.cod.card.add ((Exp.const 2).pow few)) (hν.mono fun i h c => by have := (h c).1; have := roundSize_le c.1; omega)
    (hν.mono fun i h c => (h c).2)
  refine ((samples_values (few.of_le (.of_forall fun _ => Nat.lt_two_pow_self.le)) C hC S hS).half
    (labels.keyed hC.dom.left)).congr fun i k o => ?_
  cases o <;> simp [profile, pow_succ _ (_ + e i + e i), div_div]

end LossyFunctions.Meter
