import EKEX.Cost.Circuits
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic

/-! # Building circuits that make random choices -/

noncomputable section
namespace EKEX
open Complexity
open Fintype (card)
namespace Samples
variable {α β : Type} [Bits α] [Bits β]

theorem mono {K : α → Law β} {s t : ℕ} : Samples K s → s ≤ t → Samples K t
  | ⟨r, few, f, h, close⟩, le => ⟨r, few.trans le, f, h.mono le, fun x => (close x).mono <|
      div_le_div_of_nonneg_right (Nat.cast_le.2 le) (pow_nonneg zero_le_two _)⟩

theorem congr {K : α → Law β} {s : ℕ} {L : α → Law β} (h : Samples K s) (e : ∀ x, L x = K x) : Samples L s := funext e ▸ h

variable {γ ι κ ν : Type} [Bits γ] [Bits ν] {K L : α → Law β} {l n s t u : ℕ}

/-- The coins may be named in any way. -/
theorem of_coins [Fintype κ] {f : α × (κ → Bool) → β} (few : card κ ≤ s) (h : HasCirc f s)
    (close : ∀ x, Close (s / 2 ^ 2000) (law fun c => f (x, c)) (K x)) : Samples K s := by
  have e := Fintype.equivFin κ
  refine ⟨_, few, fun y => f (y.1, fun k => y.2 (e k)),
    h.comp_proj (IsProj.id.fst.prodMk (.pi fun k => (IsProj.apply (e k)).comp IsProj.id.snd)), fun x => ?_⟩
  have := law_equiv (e.symm.arrowCongr (.refl Bool)) fun c => f (x, c)
  exact (congrArg (Close _ · _) this).mpr (close x)

theorem of_close : Samples K s → (∀ x, Close (1 / 2 ^ 2000) (K x) (L x)) → Samples L (s + 1)
  | ⟨r, few, f, h, close⟩, near => ⟨r, by omega, f, h.mono (by omega), fun x => by
      rw [Nat.cast_succ, add_div]; exact (close x).trans (near x)⟩

@[circuit] theorem pure {f : α → β} (h : HasCirc f s) : Samples (fun x => Law.pure (f x)) s :=
  ⟨0, s.zero_le, fun y => f y.1, h.comp_proj IsProj.id.fst, fun x =>
    .of_eq (law_const (f x)) (div_nonneg s.cast_nonneg (pow_nonneg zero_le_two _))⟩

theorem fair : Samples (fun _ : α => unif Bool) 1 :=
  ⟨1, le_rfl, fun y => y.2 0, (Circuit.entry Circuit.snd 0).mono (by omega), fun _ =>
    .of_eq (by rw [law, unif_fun, Law.pi_map_apply]) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))⟩

@[circuit] theorem bind {L : α → β → Law γ} (hK : Samples K s) (hL : Samples (fun y : α × β => L y.1 y.2) t) :
    Samples (fun x => (K x).bind (L x)) (s + t) := by
  obtain ⟨⟨r, few, f, hf, close⟩, ⟨r', few', g, hg, close'⟩⟩ := And.intro hK hL
  have coins {ι : Type} [Finite ι] (e : ι → Fin r ⊕ Fin r') : IsProj fun (y : α × (Fin r ⊕ Fin r' → Bool)) i => y.2 (e i) :=
    .pi fun k => (IsProj.apply (e k)).comp IsProj.id.snd
  refine of_coins (by simp; omega) ((hg.comp ((Circuit.fst.prodMk (hf.comp_proj (IsProj.id.fst.prodMk (coins .inl)))).prodMk
    ((coins .inr).hasCirc (s := 0)))).mono (by omega)) fun x => ?_
  rw [Nat.cast_add, add_div]
  refine (congrArg (Close _ · _) ?_).mpr ((close x).bind_bind fun b => close' (x, b))
  simp only [law, unif_fun, Law.iid, Law.pi_sumElim, Law.bind_map, Law.map_bind, Law.map_map]
  rfl

@[circuit] theorem map {f : α → β → γ} (hK : Samples K s) (hf : HasCirc (fun y : α × β => f y.1 y.2) t) :
    Samples (fun x => (K x).map (f x)) (s + t) := hK.bind (L := fun x b => .pure (f x b)) (pure hf)

theorem share (f : α → β) (L : α × β → Law γ) (hf : HasCirc f s) (hL : Samples L t) : Samples (fun x => L (x, f x)) (s + t) :=
  ((pure hf).bind (L := fun x b => L (x, b)) hL).congr fun _ => by rw [Law.pure_bind]

theorem after {L : β → Law γ} : Samples L s → ∀ f : α → β, HasCirc f t → Samples (fun x => L (f x)) (s + t)
  | ⟨r, few, g, h, close⟩, f, hf => ⟨r, by omega, fun y => g (f y.1, y.2),
      (h.comp ((hf.comp Circuit.fst).prodMk Circuit.snd)).mono (by omega), fun x => (close (f x)).mono <|
        div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right s t)) (pow_nonneg zero_le_two _)⟩

@[circuit] theorem prod {L : α → Law γ} (hK : Samples K s) (hL : Samples L t) : Samples (fun x => (K x).prod (L x)) (s + t) := by
  circuit [Law.prod]

@[circuit] theorem pi [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {K : α → ∀ i, Law (δ i)} (size : card ι ≤ n)
    (h : ∀ i, Samples (fun x => K x i) s) : Samples (fun x => Law.pi (K x)) (n * s) := by
  classical
  rcases isEmpty_or_nonempty α with empty | ⟨⟨x₀⟩⟩
  · exact ⟨0, by omega, fun y => empty.elim y.1, Circuit.recode ((Circuit.const true).mono (by omega))
      fun _ => ⟨(), fun y => empty.elim y.1⟩, empty.elim⟩
  obtain ⟨d⟩ := (Law.pi (K x₀)).nonempty
  have part (T : Finset ι) : Samples (fun x => Law.pi fun i => if i ∈ T then K x i else .pure (d i)) (T.card * s) := by
    induction T using Finset.induction_on with
    | empty => simpa [Law.pi_pure] using pure (Circuit.const (α := α) d)
    | insert a T new ih =>
      refine ((ih.bind (L := fun x z => (K x a).map (Function.update z a)) (((h a).after _ Circuit.fst).map
        ((IsProj.id.fst.snd.update a IsProj.id.snd).hasCirc (s := 0)))).mono ?_).congr fun x => ?_
      · rw [Finset.card_insert_of_notMem new]; linarith
      · rw [← Law.pi_update]
        refine congrArg _ (funext fun i => ?_)
        rcases eq_or_ne i a with rfl | e <;> simp [*]
  simpa using (part .univ).mono (Nat.mul_le_mul_right s size)

attribute [circuit] law Law.iid Law.bind_eq Law.pure_eq Law.map_eq

/-! ## Case distinctions: draw from every branch, and keep one -/

@[circuit] theorem cases [Fintype ν] [Faithful ν] {a : α → ν} {K : α → ν → Law β} (ha : HasCirc a t) (size : card ν ≤ n)
    (sizes : len ν + 2 * len β ≤ l) (h : ∀ v, Samples (fun x => K x v) s) :
    Samples (fun x => caseOn (a x) (K x)) (n * s + (t + n * l)) :=
  ((pi size h).map (f := fun x (z : ν → β) => z (a x)) ((Circuit.snd.lookup (ha.comp Circuit.fst)).mono
    (by simpa using Nat.mul_le_mul size sizes))).congr fun x => (Law.pi_map_apply (K x) (a x)).symm

@[circuit] theorem ite {P : α → Prop} {_ : ∀ x, Decidable (P x)} (hP : HasCirc P u) (hK : Samples K s) (hL : Samples L t)
    (size : len β ≤ l) : Samples (fun x => if P x then K x else L x) (u + s + t + 3 * l) := by
  have : Samples (fun x => ((K x).prod (L x)).map fun y => if P x then y.1 else y.2) (u + s + t + 3 * l) := by circuit
  exact this.congr fun x => by split_ifs; exacts [(Law.prod_map_fst _ _).symm, (Law.prod_map_snd _ _).symm]

/-- A condition that does not depend on the input. -/
@[circuit] theorem dite {c : Prop} {_ : Decidable c} {K : α → c → Law β} {L : α → ¬c → Law β} (hK : ∀ h, Samples (fun x => K x h) s)
    (hL : ∀ h, Samples (fun x => L x h) t) : Samples (fun x => _root_.dite c (K x) (L x)) (s + t) := by
  by_cases h : c
  · simpa only [dite_eq_left h] using (hK h).mono (Nat.le_add_right s t)
  · simpa only [dite_eq_right h] using (hL h).mono (Nat.le_add_left t s)

/-! ## Any law on a small type -/

/-- Each further fair coin doubles the precision of a biased one. -/
theorem biased (n : ℕ) : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
    ∃ μ : Law Bool, Samples (fun _ : Unit => μ) (2 * n) ∧ |μ.pr (· = true) - q| ≤ 1 / 2 ^ n := by
  induction n with
  | zero => exact fun q h₀ h₁ => ⟨.pure false, pure (Circuit.const _), by simpa [Law.pr_pure, abs_of_nonneg h₀] using h₁⟩
  | succ n ih =>
    have gate (op : Prop → Prop → Prop) [∀ a b : Bool, Decidable (op a b)] {μ : Law Bool} (h : Samples (fun _ : Unit => μ) (2 * n)) :
        Samples (fun _ : Unit => ((unif Bool).prod μ).map fun y => decide (op y.1 y.2)) (2 * (n + 1)) := by
      have truth : HasCirc (fun b : Bool => b = true) 0 := Circuit.recode Circuit.input fun i => ⟨i, fun b => bit_prop i _⟩
      exact ((fair.prod h).map (Circuit.decide (Circuit.connective op (truth.comp (Circuit.first Circuit.snd))
        (truth.comp (Circuit.second Circuit.snd))))).mono (by omega)
    intro q h₀ h₁
    rw [pow_succ, ← div_div]
    rcases le_total q (1 / 2) with low | high
    · obtain ⟨μ, h, near⟩ := ih (2 * q) (by linarith) (by linarith)
      refine ⟨_, gate And h, ?_⟩
      simp [Law.pr_map, Law.pr_prod, ex_unif_bool, Law.pr_eq_zero, abs_le] at near ⊢
      constructor <;> linarith [near.1, near.2]
    · obtain ⟨μ, h, near⟩ := ih (2 * q - 1) (by linarith) (by linarith)
      refine ⟨_, gate Or h, ?_⟩
      simp [Law.pr_map, Law.pr_prod, ex_unif_bool, Law.pr_eq_one, abs_le] at near ⊢
      constructor <;> linarith [near.1, near.2]

theorem bool (μ : Law Bool) : Samples (fun _ : α => μ) 4001 := by
  obtain ⟨ν, h, near⟩ := biased 2000 _ (μ.pr_nonneg (· = true)) (μ.pr_le_one _)
  refine (h.after _ (Circuit.const ())).of_close fun _ E => le_trans ?_ near
  have (μ : Law Bool) : μ.pr E = (Law.pure false).pr E + μ.pr (· = true) * ((Law.pure true).pr E - (Law.pure false).pr E) := by
    conv_lhs => rw [← μ.bind_pure, Law.pr_bind, ← μ.map_id, μ.map_eq_coin, ex_coin (μ.pr_nonneg _) (μ.pr_le_one _)]
    ring
  rw [this μ, this ν]
  classical
  by_cases a : E true <;> by_cases b : E false <;> simp [Law.pr_pure, a, b, abs_sub_comm, neg_add_eq_sub]

/-- Any fixed distribution on few values can be drawn. -/
theorem const [Fintype β] (μ : Law β) (size : card β ≤ n) (length : len β ≤ l) : Samples (fun _ : α => μ) (n * (4003 + 3 * l)) := by
  classical
  suffices ∀ (T : Finset β) (μ : Law β), μ.support ⊆ T → Samples (fun _ : α => μ) (T.card * (4003 + 3 * l)) from
    (this .univ μ (Finset.subset_univ _)).mono (Nat.mul_le_mul_right _ size)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun μ h => absurd (Finset.subset_empty.1 h) μ.support_nonempty.ne_empty
  | insert a T new ih =>
    intro μ sub
    rcases (μ.pr_nonneg fun b => ¬b = a).eq_or_lt with zero | pos
    · refine ((pure (Circuit.const a)).mono (by omega)).congr fun _ => ?_
      rw [← μ.map_const a, ← μ.map_congr_support fun b hb => not_not.1 (Law.pr_eq_zero_iff.1 zero.symm b hb), μ.map_id]
    have rest := ih (μ.cond fun b => ¬b = a) fun b hb =>
      have := (Law.mem_support_cond pos).1 hb
      (Finset.mem_insert.1 (sub this.1)).resolve_left this.2
    have toss := bool (α := α) (coin (μ.pr (· = a)))
    have : Samples (fun _ : α => (coin (μ.pr (· = a))).bind fun c => if c = true then .pure a else μ.cond fun b => ¬b = a) _ :=
      toss.bind (ite ((Circuit.eq Size.len_bool).comp₂ Circuit.snd (Circuit.const true)) (pure (Circuit.const a))
        (rest.after _ Circuit.fst) length)
    refine (this.mono (by rw [Finset.card_insert_of_notMem new]; linarith)).congr fun _ => Law.ext' fun φ => ?_
    rw [Law.ex_bind, ex_coin (μ.pr_nonneg _) (μ.pr_le_one _), μ.ex_eq_cond_add_cond (· = a), Law.pr_mul_ex_cond]
    simp +contextual [Law.ex_ite, Law.ex_pure]

@[circuit] theorem unif_pair [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ] : unif (ι × κ) = (unif ι).prod (unif κ) :=
  unif_prod_unif.symm

@[circuit] theorem unif_matrix {β : Type} [Finite ι] [Finite κ] [Finite β] [Nonempty β] [Finite (Matrix ι κ β)]
    [Nonempty (Matrix ι κ β)] : unif (Matrix ι κ β) = unif (ι → κ → β) := rfl

attribute [circuit] fair unif_pi

/-! ## Rejection -/

/-- Draws from `μ` up to `n` times, until the result lies in `E`. -/
def tries {β : Type} (μ : Law β) (E : β → Prop) [DecidablePred E] (d : β) : ℕ → Law β
  | 0 => .pure d
  | n + 1 => μ.bind fun b => if E b then .pure b else tries μ E d n

theorem ex_tries {β : Type} (μ : Law β) (E : β → Prop) [DecidablePred E] (d : β) (φ : β → ℝ) (n : ℕ) :
    (tries μ E d n).ex φ = (μ.cond E).ex φ + (1 - μ.pr E) ^ n * (φ d - (μ.cond E).ex φ) := by
  induction n with
  | zero => simp [tries, Law.ex_pure]
  | succ n ih =>
    have (b : β) : (if E b then Law.pure b else tries μ E d n).ex φ =
        (if E b then φ b else 0) + if E b then 0 else (tries μ E d n).ex φ := by split_ifs <;> simp [Law.ex_pure]
    rw [tries, Law.ex_bind, funext this, Law.ex_add, ← Law.pr_mul_ex_cond, Law.ex_ite, ih]
    ring

theorem unlucky {q : ℝ} (h : 1 ≤ n * q) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (k : ℕ) : (1 - q) ^ (n * k) ≤ 1 / 2 ^ k := by
  rw [pow_mul, ← one_div_pow, one_div]
  gcongr
  exact (Real.one_sub_pow_le_inv h₀ h₁ n).trans (inv_anti₀ two_pos (by linarith))

/-- Conditioning on an event that has probability at least `1 / n` unless it is impossible. In that case the result is `d`. -/
theorem reject {E : α → β → Prop} (d : β) (hK : Samples K s) (hE : HasCirc (fun y : α × β => E y.1 y.2) t) (size : len β ≤ l)
    (likely : ∀ x, (K x).pr (E x) ≠ 0 → 1 ≤ n * (K x).pr (E x)) :
    Samples (fun x => if (K x).pr (E x) = 0 then .pure d else (K x).cond (E x)) (n * 2000 * (s + t + 3 * l) + 1) := by
  classical
  have loop (k : ℕ) : Samples (fun x => tries (K x) (E x) d k) (k * (s + t + 3 * l)) := by
    induction k with
    | zero => exact (pure (Circuit.const d)).mono (by omega)
    | succ k ih => exact (hK.bind (ite hE (pure Circuit.snd) (ih.after _ Circuit.fst) size)).mono (by linarith)
  refine (loop _).of_close fun x F => ?_
  generalize 2000 = k
  rw [Law.pr_eq (tries ..), ex_tries, ← Law.pr_eq, ← Law.pr_pure d F]
  split_ifs with zero
  · simp [zero]
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.2 (Law.pr_le_one _ _)) _)]
  refine (mul_le_mul (unlucky (likely x zero) (Law.pr_nonneg _ _) (Law.pr_le_one _ _) k) ?_ (abs_nonneg _) (by positivity)).trans (mul_one _).le
  rw [abs_le]
  constructor <;> linarith [(Law.pure d).pr_nonneg F, (Law.pure d).pr_le_one F, ((K x).cond (E x)).pr_nonneg F, ((K x).cond (E x)).pr_le_one F]

/-- Conditioning on an event of probability at least `1 / n`. -/
theorem cond {E : α → β → Prop} (n : ℕ) (likely : ∀ x, 1 ≤ n * (K x).pr (E x)) [Nonempty β] (hK : Samples K s)
    (hE : HasCirc (fun y : α × β => E y.1 y.2) t) (size : len β ≤ l) :
    Samples (fun x => (K x).cond (E x)) (n * 2000 * (s + t + 3 * l) + 1) :=
  (reject (Classical.arbitrary β) hK hE size fun x _ => likely x).congr fun x =>
    (ite_eq_right fun zero => by have := likely x; rw [zero] at this; linarith).symm

end Samples
end EKEX
