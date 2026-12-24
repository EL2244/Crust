import CliqueToHypergraph.Circuits.Threshold
import CliqueToHypergraph.Signs.Basic

/-!
# Computing exactly with real numbers in a Boolean circuit

A real function is *easy* if it is a linear combination, with any real coefficients, of a few bits that small circuits
compute. Easy functions can be added, multiplied and clipped, and two of them can be compared, since that is a threshold
gate. For maps between bit strings we use the library's `LocalCirc f s`: each output bit has a circuit of size `s`.

Every rule gives an explicit size, which is a polynomial in the sizes that it is given.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {X Y Y' ι : Type} [Bits X] [Bits Y] [Bits Y'] [Fintype ι] {s t u : ℕ}

open Classical in
/-- A circuit of size `s` decides `p`. -/
def Easy (s : ℕ) (p : X → Prop) : Prop := HasCirc (fun x => decide (p x)) s

open Classical in
/-- The function `f` is a real linear combination of at most `s` bits, each of which has a circuit of size `s`. -/
def EasyReal (s : ℕ) (f : X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (p : ι → X → Prop),
    Fintype.card ι ≤ s ∧ (∀ i, Easy s (p i)) ∧ ∀ x, f x = ∑ i, if p i x then a i else 0

/-! ## Predicates -/

theorem localCirc_bool {f : X → Bool} : LocalCirc f s ↔ HasCirc f s :=
  ⟨fun h => by simpa using h.hasCirc, HasCirc.localCirc⟩

theorem easy_iff {p : X → Prop} [DecidablePred p] : Easy s p ↔ HasCirc (fun x => decide (p x)) s :=
  ⟨fun h => HasCirc.congr h fun _ => decide_eq_decide.2 .rfl, fun h => h.congr fun _ => decide_eq_decide.2 .rfl⟩

namespace Easy

variable {p q : X → Prop}

theorem mono (h : Easy s p) (le : s ≤ t) : Easy t p := HasCirc.mono h le

theorem congr (h : Easy s p) (e : ∀ x, q x ↔ p x) : Easy s q := (funext fun x => propext (e x) : q = p) ▸ h

theorem const (P : Prop) : Easy 0 fun _ : X => P := (IsProj.const _).hasCirc

theorem bit {f : X → Bool} (h : LocalCirc f s) : Easy s fun x => f x = true :=
  easy_iff.2 ((localCirc_bool.1 h).congr (by simp))

theorem localCirc [DecidablePred p] (h : Easy s p) : LocalCirc (fun x => decide (p x)) s := (easy_iff.1 h).localCirc

theorem op (op : Prop → Prop → Prop) (hp : Easy s p) (hq : Easy t q) : Easy (s + t + 1) fun x => op (p x) (q x) := by
  classical
  exact easy_iff.2 ((HasCirc.boolOp (fun a b => decide (op a b)) (easy_iff.1 hp) (easy_iff.1 hq)).congr (by simp))

theorem not (h : Easy s p) : Easy (s + 1) fun x => ¬ p x := op (fun a _ => ¬ a) h (const True)
theorem and (hp : Easy s p) (hq : Easy t q) : Easy (s + t + 1) fun x => p x ∧ q x := op And hp hq
theorem or (hp : Easy s p) (hq : Easy t q) : Easy (s + t + 1) fun x => p x ∨ q x := op Or hp hq
theorem iff (hp : Easy s p) (hq : Easy t q) : Easy (s + t + 1) fun x => p x ↔ q x := op Iff hp hq
theorem imp (hp : Easy s p) (hq : Easy t q) : Easy (s + t + 1) fun x => p x → q x := op (· → ·) hp hq

theorem all {p : ι → X → Prop} (h : ∀ i, Easy s (p i)) : Easy (Fintype.card ι * (s + 1)) fun x => ∀ i, p i x := by
  classical
  exact easy_iff.2 ((HasCirc.decideForall fun i => easy_iff.1 (h i)).congr (by simp))

theorem any {p : ι → X → Prop} (h : ∀ i, Easy s (p i)) : Easy (Fintype.card ι * (s + 1)) fun x => ∃ i, p i x := by
  classical
  exact easy_iff.2 ((HasCirc.decideExists fun i => easy_iff.1 (h i)).congr (by simp))

end Easy

/-! ## Calling one circuit from another -/

theorem localCirc_call {g : Y → Y'} {f : X → Y} (hg : LocalCirc g s) (hf : LocalCirc f t) :
    LocalCirc (fun x => g (f x)) ((2 * s + 1) * (t + 1)) :=
  (hg.comp hf).mono (by rw [mul_add_one]; omega)

theorem localCirc_pair {f : X → Y} {g : X → Y'} (hf : LocalCirc f s) (hg : LocalCirc g t) :
    LocalCirc (fun x => (f x, g x)) (s + t) :=
  (hf.mono (Nat.le_add_right _ _)).prodMk (hg.mono (Nat.le_add_left _ _))

/-- One output of a circuit. -/
theorem localCirc_apply {f : X → ι → Y} (h : LocalCirc f s) (i : ι) : LocalCirc (fun x => f x i) s :=
  (IsProj.apply (δ := fun _ : ι => Y) i).comp_local h

theorem localCirc_op (op : Bool → Bool → Bool) {f g : X → Bool} (hf : LocalCirc f s) (hg : LocalCirc g t) :
    LocalCirc (fun x => op (f x) (g x)) (s + t + 1) :=
  (HasCirc.boolOp op (localCirc_bool.1 hf) (localCirc_bool.1 hg)).localCirc

theorem localCirc_not {f : X → Bool} (hf : LocalCirc f s) : LocalCirc (fun x => !f x) (s + 1) :=
  (localCirc_bool.1 hf).not.localCirc

theorem localCirc_ite {p : X → Prop} [DecidablePred p] {f g : X → Bool} (hp : Easy u p) (hf : LocalCirc f s)
    (hg : LocalCirc g t) : LocalCirc (fun x => if p x then f x else g x) (u + s + t + 3) := by
  simpa using (HasCirc.ifThenElse (easy_iff.1 hp) (localCirc_bool.1 hf) (localCirc_bool.1 hg)).localCirc

theorem Easy.call {p : Y → Prop} (hp : Easy s p) {f : X → Y} (hf : LocalCirc f t) :
    Easy ((2 * s + 1) * (t + 1)) fun x => p (f x) :=
  localCirc_bool.1 (localCirc_call (HasCirc.localCirc hp) hf)

theorem Easy.rewire {p : Y → Prop} (hp : Easy s p) {f : X → Y} (hf : IsProj f) : Easy s fun x => p (f x) :=
  HasCirc.comp_proj hp hf

/-! ## Real functions -/

namespace EasyReal

variable {f g : X → ℝ}

theorem mono (h : EasyReal s f) (le : s ≤ t) : EasyReal t f :=
  let ⟨ι, _, a, p, few, easy, e⟩ := h
  ⟨ι, _, a, p, few.trans le, fun i => (easy i).mono le, e⟩

theorem congr (h : EasyReal s f) (e : ∀ x, g x = f x) : EasyReal s g := (funext e : g = f) ▸ h

theorem indicator {p : X → Prop} [DecidablePred p] (h : Easy s p) (c : ℝ) :
    EasyReal (s + 1) fun x => if p x then c else 0 :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => p, by simp, fun _ => h.mono s.le_succ, fun x => by
    by_cases hx : p x <;> simp [hx]⟩

theorem const (c : ℝ) : EasyReal 1 fun _ : X => c := (indicator (.const True) c).congr (by simp)

theorem zero : EasyReal 0 fun _ : X => 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, fun i => i.elim, by simp⟩

theorem add (hf : EasyReal s f) (hg : EasyReal t g) : EasyReal (s + t) fun x => f x + g x := by
  obtain ⟨ι, _, a, p, few, easy, e⟩ := hf
  obtain ⟨κ, _, b, q, few', easy', e'⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim p q, by rw [Fintype.card_sum]; omega, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [(easy i).mono (Nat.le_add_right _ _), (easy' j).mono (Nat.le_add_left _ _)]
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ _ (e x) (e' x)

theorem const_mul (c : ℝ) (h : EasyReal s f) : EasyReal s fun x => c * f x :=
  let ⟨ι, _, a, p, few, easy, e⟩ := h
  ⟨ι, _, fun i => c * a i, p, few, easy, fun x => by simp only [e, mul_sum, mul_ite, mul_zero]⟩

theorem neg (h : EasyReal s f) : EasyReal s fun x => -f x := (h.const_mul (-1)).congr (by simp)

theorem div_const (c : ℝ) (h : EasyReal s f) : EasyReal s fun x => f x / c :=
  (h.const_mul c⁻¹).congr fun _ => div_eq_inv_mul _ _

theorem sub (hf : EasyReal s f) (hg : EasyReal t g) : EasyReal (s + t) fun x => f x - g x :=
  (hf.add hg.neg).congr fun _ => sub_eq_add_neg _ _

theorem mul (hf : EasyReal s f) (hg : EasyReal t g) : EasyReal ((s + 1) * (t + 1)) fun x => f x * g x := by
  obtain ⟨ι, _, a, p, few, easy, e⟩ := hf
  obtain ⟨κ, _, b, q, few', easy', e'⟩ := hg
  refine ⟨ι × κ, inferInstance, fun k => a k.1 * b k.2, fun k x => p k.1 x ∧ q k.2 x, ?_,
    fun k => ((easy k.1).and (easy' k.2)).mono (by rw [add_one_mul, mul_add_one]; omega), fun x => ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul (by omega) (by omega)
  · simp only [e, e', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases p i x <;> by_cases q j x <;> simp [*]

theorem sq (h : EasyReal s f) : EasyReal ((s + 1) ^ 2) fun x => f x ^ 2 := by simpa only [pow_two] using h.mul h

theorem sum (T : Finset ι) {f : ι → X → ℝ} (h : ∀ i, EasyReal s (f i)) :
    EasyReal (Fintype.card ι * s) fun x => ∑ i ∈ T, f i x := by
  classical
  refine mono (s := T.card * s) ?_ (Nat.mul_le_mul_right _ (card_le_univ T))
  induction T using Finset.induction_on with
  | empty => simpa using zero
  | insert i T hi ih =>
    simpa only [sum_insert hi, card_insert_of_notMem hi, add_one_mul, add_comm s] using (h i).add ih

/-- A product of a constant number of factors. -/
theorem prod (T : Finset ι) {f : ι → X → ℝ} (h : ∀ i, EasyReal s (f i)) :
    EasyReal ((2 * s + 2) ^ Fintype.card ι) fun x => ∏ i ∈ T, f i x := by
  classical
  refine mono (s := (2 * s + 2) ^ T.card) ?_ (Nat.pow_le_pow_right (by omega) (card_le_univ T))
  induction T using Finset.induction_on with
  | empty => simpa using const 1
  | insert i T hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi]
    have : 1 ≤ (2 * s + 2) ^ T.card := Nat.one_le_pow _ _ (by omega)
    exact ((h i).mul ih).mono ((Nat.mul_le_mul_left _ (Nat.add_le_add_left this _)).trans_eq (by ring))

theorem ite {p : X → Prop} [DecidablePred p] (hp : Easy u p) (hf : EasyReal s f) (hg : EasyReal t g) :
    EasyReal ((u + 3) * (s + t + 2)) fun x => if p x then f x else g x := by
  refine ((((indicator (hp.mono u.le_succ) 1).mul hf).add ((indicator hp.not 1).mul hg)).congr fun x => ?_).mono ?_
  · by_cases h : p x <;> simp [h]
  · rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)

theorem sgn {b : X → Bool} (h : LocalCirc b s) : EasyReal ((s + 3) * 4) fun x => sgn (b x) :=
  ite (.bit h) (const 1) (const (-1))

/-- A product of any number of signs. -/
theorem prod_sgn (T : Finset ι) {b : ι → X → Bool} (h : ∀ i, LocalCirc (b i) s) :
    EasyReal ((Fintype.card ι * (s + 1) + 3) * 4) fun x => ∏ i ∈ T, CliqueToHypergraph.sgn (b i x) := by
  classical
  obtain ⟨c, hc, e⟩ : ∃ c : X → Bool, LocalCirc c (T.card * (s + 1)) ∧
      ∀ x, ∏ i ∈ T, CliqueToHypergraph.sgn (b i x) = CliqueToHypergraph.sgn (c x) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => true, (IsProj.const _).localCirc, by simp⟩
    | insert i T hi ih =>
      obtain ⟨c, hc, e⟩ := ih
      exact ⟨_, (localCirc_op (· == ·) (h i) hc).mono (by rw [card_insert_of_notMem hi, add_one_mul]; omega),
        fun x => by rw [prod_insert hi, e, sgn_beq]⟩
  exact (sgn (hc.mono (Nat.mul_le_mul_right _ (card_le_univ T)))).congr e

/-- A sum over a set that the circuit computes. -/
theorem sum_mem {V : X → Finset ι} {f : ι → X → ℝ} (hV : ∀ i, Easy u fun x => i ∈ V x) (h : ∀ i, EasyReal s (f i)) :
    EasyReal (Fintype.card ι * ((u + 3) * (s + 2))) fun x => ∑ i ∈ V x, f i x := by
  classical
  exact (sum univ fun i => ite (hV i) (h i) zero).congr fun x => by rw [← sum_filter]; congr 1; ext; simp

theorem card {V : X → Finset ι} (hV : ∀ i, Easy u fun x => i ∈ V x) :
    EasyReal (Fintype.card ι * ((u + 3) * 3)) fun x => ((V x).card : ℝ) :=
  (sum_mem hV fun _ => const 1).congr (by simp)

/-- Comparing two easy functions is a threshold gate. -/
theorem lt (hf : EasyReal s f) (hg : EasyReal t g) : Easy (17 * (s + t + 2) ^ 4) fun x => f x < g x := by
  classical
  obtain ⟨ι, _, a, p, few, easy, e⟩ := (hg.sub hf).mono (add_comm t s).le
  generalize s + t = r at *
  have bits : HasCirc (fun x i => decide (p i x)) _ := HasCirc.pi_const fun i => easy_iff.1 (easy i)
  refine easy_iff.2 ((((hasCirc_threshold a).comp bits).congr fun x => ?_).mono ?_)
  · have e : g x - f x = _ := e x
    simp only [decide_eq_true_eq, decide_eq_decide, ← sub_pos (a := g x), e]
  · have h₁ : (Fintype.card ι + 2) ^ 4 ≤ (r + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    have h₂ : Fintype.card ι * r ≤ (r + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (r + 2) ^ 2 ≤ (r + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem le (hf : EasyReal s f) (hg : EasyReal t g) : Easy (17 * (t + s + 2) ^ 4 + 1) fun x => f x ≤ g x :=
  (hg.lt hf).not.congr fun _ => not_lt.symm

theorem max (hf : EasyReal s f) (hg : EasyReal t g) : EasyReal (20 * (s + t + 2) ^ 5) fun x => max (f x) (g x) := by
  refine ((ite (hf.lt hg) hg hf).congr fun x => ?_).mono ?_
  · split_ifs with h
    exacts [max_eq_right h.le, max_eq_left (not_lt.1 h)]
  · have : 1 ≤ (s + t + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ _ 4, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem min (hf : EasyReal s f) (hg : EasyReal t g) : EasyReal (20 * (s + t + 2) ^ 5) fun x => min (f x) (g x) :=
  (hf.neg.max hg.neg).neg.congr fun x => by rcases le_total (f x) (g x) with h | h <;> simp [h]

theorem abs (h : EasyReal s f) : EasyReal (20 * (2 * s + 2) ^ 5) fun x => |f x| :=
  ((h.max h.neg).congr fun _ => abs_eq_max_neg).mono (by rw [two_mul])

theorem clip (h : EasyReal s f) : EasyReal (20 * (1 + 20 * (1 + s + 2) ^ 5 + 2) ^ 5) fun x => clip (f x) :=
  (const _).max ((const _).min h)

theorem call {g : Y → ℝ} (hg : EasyReal s g) {f : X → Y} (hf : LocalCirc f t) :
    EasyReal ((2 * s + 1) * (t + 1)) fun x => g (f x) :=
  let ⟨ι, _, a, p, few, easy, e⟩ := hg
  ⟨ι, inferInstance, a, fun i x => p i (f x), few.trans (by rw [mul_add_one]; omega), fun i => (easy i).call hf,
    fun _ => e _⟩

theorem call₂ {g : Y → Y' → ℝ} (hg : EasyReal s (Function.uncurry g)) {f : X → Y} {f' : X → Y'} (hf : LocalCirc f t)
    (hf' : LocalCirc f' u) : EasyReal ((2 * s + 1) * (t + u + 1)) fun x => g (f x) (f' x) :=
  hg.call (localCirc_pair hf hf')

theorem rewire {g : Y → ℝ} (hg : EasyReal s g) {f : X → Y} (hf : IsProj f) : EasyReal s fun x => g (f x) :=
  let ⟨ι, _, a, p, few, easy, e⟩ := hg
  ⟨ι, _, a, fun i x => p i (f x), few, fun i => (easy i).rewire hf, fun _ => e _⟩

theorem finite_range (h : EasyReal s f) : ∃ V : Finset ℝ, ∀ x, f x ∈ V := by
  classical
  obtain ⟨ι, _, a, p, -, -, e⟩ := h
  exact ⟨univ.image fun S : Finset ι => ∑ i ∈ S, a i, fun x =>
    mem_image.2 ⟨univ.filter (p · x), mem_univ _, by rw [e, sum_filter]⟩⟩

end EasyReal

end CliqueToHypergraph
