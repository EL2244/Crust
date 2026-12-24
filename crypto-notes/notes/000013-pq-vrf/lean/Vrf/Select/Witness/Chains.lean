import Vrf.Select.Witness.Tuples
import Vrf.Select.Proof.ClassicalTop
/-! # Witnesses, a broken variant and pins for the chain lemma -/
noncomputable section
namespace Vrf.Select.Witness
open Classical Common Quantum Function Vrf.Qrom
open scoped ENNReal
attribute [-instance] Subtype.instDecidableEq

/-! ## Pins and numbers -/
theorem bound_zero {W ε M : ℝ} (h : 0 ≤ ε) : chainBound W ε M 0 = W * ε ∧ sharedBound W ε M 0 = W * ε := by
  simp [chainBound, sharedBound, Real.sq_sqrt h]
theorem shared_one {W ε M : ℝ} : sharedBound W ε M 1 = (1 + (4 * W) ^ 2 / M) * W * (√ε + √W / √M) ^ 2 := by simp [sharedBound]
/-- Four digests of 256 bits, the share 2^-128 and the work 2^120: the bound is below 2^-7. -/
theorem numbers : chainBound (2 ^ 120) (1 / 2 ^ 128) (2 ^ 256) 4 ≤ 1 / 2 ^ 7 := by
  have a : √((2 : ℝ) ^ 120) = 2 ^ 60 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : √((1 : ℝ) / 2 ^ 128) = 1 / 2 ^ 64 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have c : √((2 : ℝ) ^ 256) = 2 ^ 128 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [chainBound, a, b, c]; norm_num

/-! ## A chain of two digests -/
section
variable (D C : Type) [Fintype D] [Nonempty D] [Fintype C] [Nonempty C]
/-- A first message, a second message with the first digest, and the last call on the second digest. -/
abbrev Pt := (ℕ ⊕ D × ℕ) ⊕ D
abbrev Pt.Ans : Pt D → Type := Two (fun _ => D) fun _ => C
instance (z : Pt D) : Fintype (Pt.Ans D C z) := by cases z <;> infer_instance
instance (z : Pt D) : Nonempty (Pt.Ans D C z) := by cases z <;> infer_instance
variable {D C}
/-- The answer f m is lucky for the transcript m. -/
def two (f : (Fin 2 → Pt D) → C) : Chain (Pt.Ans D C) (Pt D) (J := 2) fun _ => D where
  cell := id
  uses _ _ := True
  kind z i := ∃ x, z = .inl x ∧ (i = 0 ↔ x.isLeft)
  digest _ z v := match z, v with | .inl _, v => v | .inr h, _ => h
  want i m k := match (if i = 0 then m 1 else k) with | .inl (.inr x) => x.1 | .inr h => h | _ => Classical.arbitrary _
  lucky g m k := (∀ i, (m i).isLeft) ∧ ∃ h, k = .inr h ∧ g (.inr h) = f m
instance (f : (Fin 2 → Pt D) → C) (k) : Fintype ((two f).Cell k) := Fintype.subtypeEq k
theorem two_ok (f : (Fin 2 → Pt D) → C) : (two f).Ok (fun z => unif _) all (Fintype.card C : ℝ)⁻¹ ∧ (two f).Apart := by
  refine ⟨⟨?_, fun i m m' k e => ?_, fun g m m' k e l => (funext fun i => e i trivial : m = m') ▸ l, ?_, fun g m k => ?_⟩, ?_⟩
  · rintro _ i ⟨x, rfl, -⟩; exact ⟨rfl, PMF.map_id _, fun _ e => e⟩
  · fin_cases i
    · simp only [two]; rw [if_pos (by simp), if_pos (by simp), e 1 trivial (by simp)]
    · simp [two]
  · rintro g m _ ⟨l, h, rfl, -⟩
    exact ⟨rfl, fun i _ e => by have := l i; rw [show m i = .inr h from e] at this; cases this⟩
  · rcases k with x | h
    · rw [(mean_ind_eq_zero ..).2 fun _ _ ⟨_, _, e, _⟩ => nomatch e]; exact zero_le
    · refine (mean_ind_mono (E' := fun w => w ⟨.inr h, rfl⟩ = f m) _ fun w _ ⟨_, h', e, l⟩ => by
        cases e; exact (dif_pos rfl).symm.trans l).trans ?_
      refine (Common.mean_map _ _ fun c : C => ind (c = f m)).ge.trans (le_of_eq ?_)
      refine (congrArg (Common.mean · _) (tables_eval (fun z : (two f).Cell (.inr h) => unif (Pt.Ans D C z)) ⟨.inr h, rfl⟩)).trans ?_
      refine (mean_ind_eq (unif C) _).trans ?_
      rw [unif_apply, ENNReal.ofReal_inv_of_pos (by simp [Fintype.card_pos]), ENNReal.ofReal_natCast]
  · rintro _ i j ⟨x, rfl, a⟩ ⟨y, e, b⟩
    cases e; cases x <;> fin_cases i <;> fin_cases j <;> simp_all
instance : Nonempty (Chain (Pt.Ans D C) (Pt D) (J := 2) fun _ => D) := ⟨two fun _ => Classical.arbitrary _⟩
/-- The honest run makes the three calls. -/
def honest : Prog (Pt D ⊕ Empty) (Two (Pt.Ans D C) fun _ => Unit) (D × D × C) :=
  .ask (.inl (.inl (.inl 0))) fun a => .ask (.inl (.inl (.inr (a, 0)))) fun b => .ask (.inl (.inr b)) fun c => .ret (a, b, c)
def script (y : D × D × C) : (Fin 2 → Pt D) × Pt D := (![.inl (.inl 0), .inl (.inr (y.1, 0))], .inr y.2.1)
/-- It meets the premises, and it wins with the share of lucky answers. -/
theorem honest_wins (f : (Fin 2 → Pt D) → C) : Player all (all ∘ (two f).cell) 0 0 3 (honest (D := D) (C := C)) ∧
    Implies (fun _ => unif _) Env.closed honest (fun y => y.2.2 = f (script y).1)
      (fun g y => (two f).Hit g (script y).1 (script y).2) ∧
    passes (fun _ => unif _) Env.closed honest (fun y => y.2.2 = f (script y).1) = (Fintype.card C : ℝ≥0∞)⁻¹ := by
  refine ⟨player ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩, implies_pure _ (fun _ => rfl) fun g t =>
    ⟨fun i _ => ?_, fun i => by fin_cases i <;> rfl, _, rfl, t⟩, ?_⟩
  · fin_cases i <;> exact ⟨⟨_, rfl, by simp⟩, rfl⟩
  · rw [passes, ← mean_ind_true, law_map, Common.mean_map]
    simp [Env.law, Core.beside, Env.random, honest, lawWith, PMF.map_bind, PMF.pure_map, script, mean_ind_eq]
    exact (congrArg _ (funext fun _ => (congrArg _ (funext fun _ => Common.mean_const _ (Fintype.card C : ℝ≥0∞)⁻¹)).trans
      (Common.mean_const ..))).trans (Common.mean_const ..)
end
/-- At digests of 256 bits and the share 2^-128. -/
theorem two_at (f : (Fin 2 → Pt (Fin (2 ^ 256))) → Fin (2 ^ 128)) :
    (two f).Ok (fun z => unif _) all (1 / 2 ^ 128) ∧ (2 : ℝ) ^ 256 ≤ Fintype.card (Fin (2 ^ 256)) := by
  have := (two_ok f).1
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← one_div] at this
  exact ⟨this, by rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]⟩

/-! ## Without the order of the links the claim fails -/
/-- The classical claim for chains in which want may read any point. -/
def Unordered : Prop := ∀ (Z α : Type) (V : Z → Type) (J : ℕ) (D : Type) (C : Chain V Z (J := J) fun _ => D) [∀ z, Fintype (V z)]
  [Fintype D] [Nonempty D] ν (p : Prog (Z ⊕ Empty) (Two V fun _ => Unit) α) test (script : α → (Fin J → Z) × Z) (h : ℕ) (ε : ℝ),
  C.cell = id → C.Apart → (∀ z i, C.kind z i → (ν z).map (C.digest i z) = unif D) → (∀ k i, C.uses k i) →
  (∀ g m k, C.lucky g m k → ∀ i, m i ≠ k) → (∀ g m k, mean (ν k) (fun v => ind (C.lucky (update g k v) m k)) ≤ .ofReal ε) →
  Law.Calls (fun _ => true) p h → Implies ν Env.closed p test (fun g y => C.Hit g (script y).1 (script y).2) →
  passes ν Env.closed p test ≤ .ofReal ((h + J + 1) * ε + 3 * (h + J + 1) ^ 2 / (2 * Fintype.card D))
section
variable {P D C α : Type}
abbrev Wide (P D C : Type) : P ⊕ (P → D) → Type := Two (fun _ => D) fun _ => C
/-- Asks the listed points, and then the last call on the table of their digests. -/
def gather : List P → (P → D) → Prog ((P ⊕ (P → D)) ⊕ Empty) (Two (Wide P D C) fun _ => Unit) ((P → D) × C)
  | [], a => .ask (.inl (.inr a)) fun c => .ret (a, c)
  | x :: l, a => .ask (.inl (.inl x)) fun v => gather l (update a x v)
theorem gather_calls (l : List P) (a : P → D) : Law.Calls (fun _ => true) (gather (C := C) l a) (l.length + 1) := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, fun _ => trivial⟩
  | cons x l ih => exact ⟨by simp, fun v => ih _⟩
theorem given_gather (g : Table (Wide P D C)) (l : List P) (a : P → D) (e : ∀ x, x ∉ l → a x = g (.inl x)) :
    given g (gather l a) = pure (fun x => g (.inl x), g (.inr fun x => g (.inl x))) := by
  induction l generalizing a with
  | nil => obtain rfl : a = fun x => g (.inl x) := funext fun x => e x (by simp); rfl
  | cons x l ih =>
    refine ih _ fun y hy => ?_
    by_cases n : y = x
    · subst n; exact update_self ..
    · rw [update_of_ne n]; exact e y (by simp [n, hy])
end
/-- The last input lists two digests for each of four oracles, so sixteen transcripts stand behind it. -/
theorem not_unordered : ¬ Unordered := fun h => by
  let P := Fin 4 × Bool; let D := Fin (2 ^ 20); let C := Fin 4 → Bool
  letI (z : P ⊕ (P → D)) : Fintype (Wide P D C z) := by cases z <;> infer_instance
  haveI (z : P ⊕ (P → D)) : Nonempty (Wide P D C z) := by cases z <;> infer_instance
  have := h _ _ (Wide P D C) 4 D ⟨id, fun _ _ => True, fun z i => ∃ b, z = .inl (i, b),
      fun _ z v => match z, v with | .inl _, v => v | .inr _, _ => 0,
      fun i m k => match m i, k with | .inl x, .inr a => a x | _, _ => 0,
      fun g m k => ∃ a, k = .inr a ∧ ∀ i, m i = .inl (i, g (.inr a) i)⟩ (fun _ => unif _)
    (gather (Finset.univ : Finset P).toList 0) (fun _ => True) (fun y => (fun i => .inl (i, y.2 i), .inr y.1)) _ (1 / 16) rfl
    (fun _ i j ⟨_, a⟩ ⟨_, b⟩ => by cases a.symm.trans b; rfl) (by rintro _ i ⟨b, rfl⟩; exact PMF.map_id _) (fun _ _ => trivial)
    (by rintro g m _ ⟨a, rfl, l⟩ i e; cases (l i).symm.trans e) (fun g m k => ?_) (gather_calls ..)
    (implies_pure _ (fun g => given_gather g _ _ fun x n => (n (by simp)).elim) fun g _ =>
      ⟨fun i _ => ⟨⟨_, rfl⟩, rfl⟩, _, rfl, fun _ => rfl⟩)
  · rw [passes_all, ENNReal.one_le_ofReal] at this
    norm_num [P, D] at this
  · rcases k with x | a
    · rw [(mean_ind_eq_zero ..).2 fun _ _ ⟨_, e, _⟩ => nomatch e]; exact zero_le
    · refine (mean_ind_mono (E' := fun v : C => v = fun i => ((m i).getLeft?.map Prod.snd).getD false) _
        fun v _ ⟨_, e, l⟩ => by cases e; exact funext fun i => by rw [l i, Qrom.upd_self]; rfl).trans ?_
      refine (mean_ind_eq (unif C) _).le.trans ?_
      rw [unif_apply, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      exact le_of_eq (by simp [C])
end Vrf.Select.Witness
