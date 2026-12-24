import EKEX.Observers
import EKEX.Quantum.Draws
import EKEX.Quantum.Models

/-! # Quantum circuits as random functions

A circuit that contains Eve queries the hash function, and we keep count of its gates and of its unrestored qubits separately. Once it
has been amplified, the gates far outnumber the qubits, and one size is enough. -/

noncomputable section
namespace EKEX
open Complexity Shared.Quantum
variable {G : GateSet} {α β γ : Type} [Bits α] [Bits β] [Bits γ] {T T' g g' q q' : ℝ} {s : ℕ}

/-- The solver's random oracle. -/
abbrev LongHash : Type := (LongInput → Bool) → Block

/-- `P` holds for all but a share 2⁻²⁰⁰ of the oracles. -/
def Mostly (P : LongHash → Prop) : Prop := ((unif LongHash).pr fun H => ¬P H) ≤ 1 / 2 ^ 200

theorem Mostly.mono {P Q : LongHash → Prop} (h : Mostly P) (imp : ∀ H, P H → Q H) : Mostly Q :=
  (Law.pr_mono _ fun H => mt (imp H)).trans h

/-- A quantum circuit of `g` gates that queries the hash function `H` reads `x` and draws from `K H x`. When it is run, its result used,
and it is run backwards, all but `q` of its qubits are restored. -/
def Tests (G : GateSet) (K : Hash → α → Law β) (g q : ℝ) : Prop := letI := shortModel G; Draws K g q

/-- The same with the solver's oracle, for a circuit of size `g + 2¹⁰ q ≤ T`. -/
def Quantum (G : GateSet) (K : LongHash → α → Law β) (T : ℝ) : Prop :=
  letI := longModel G; ∃ g q, Draws K g q ∧ g + 2 ^ 10 * q ≤ T

/-- Independent runs. -/
theorem Draws.pi [Model] {J : Type} [Fintype J] {K : J → Oracle → α → Law β} {g q : J → ℝ} (h : ∀ j, Draws (K j) (g j) (q j)) :
    Draws (fun H x => Law.pi fun j => K j H x) (∑ j, g j) (∑ j, q j) := by
  suffices numbered : ∀ n (K : Fin n → Oracle → α → Law β) {g q : Fin n → ℝ}, (∀ j, Draws (K j) (g j) (q j)) →
      Draws (fun H x => Law.pi fun j => K j H x) (∑ j, g j) (∑ j, q j) by
    have e := Fintype.equivFin J
    rw [← e.symm.sum_comp g, ← e.symm.sum_comp q]
    suffices order : Selects fun (y : Fin (Fintype.card J) → β) j => y (e j) from
      ((numbered _ _ fun i => h (e.symm i)).select order).congr fun H x => by simp [Law.pi_map_comp _ e.injective]
    refine ⟨fun i => ⟨e i.1, i.2⟩, fun ⟨a, _⟩ ⟨b, _⟩ same => ?_, fun _ _ => rfl⟩
    obtain rfl : a = b := e.injective (congrArg Sigma.fst same)
    cases same; rfl
  intro n
  induction n with
  | zero =>
    intro K g q _
    have : IsEmpty (Idx (Fin 0 → β)) := ⟨(·.1.elim0)⟩
    have nothing : IsWiring (α := Fin 0 → Bool) (β := Raw (Fin 0 → β))
        ⟨fun _ => 0, fun _ _ => false, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩ :=
      ⟨⟨(·.1.elim0), (·.1.1.elim0), (·.1.elim0), (·.1.1.elim0)⟩, (·.1.elim0)⟩
    exact ⟨_, ((Gives.coins (Fin 0)).forget (nothing.trans .withUnit)).mono (by simp) (by simp),
      fun H x => .of_eq (Subsingleton.elim _ _) (by positivity)⟩
  | succ n ih =>
    intro K g q h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    obtain ⟨w, hw⟩ := IsWiring.uncons (n := n) (α := β)
    refine (((h 0).pair ((ih _ fun j => h j.succ).ignore .fst)).select (f := Fin.consEquiv fun _ => β)
      ⟨w, w.injective, fun j y => by rw [← hw, Equiv.symm_apply_apply]⟩).congr fun H x => ?_
    rw [Law.pi_finCons]; rfl

/-! ## Circuits that contain Eve -/
section
variable {K : Hash → α → Law β}

theorem Tests.mono (h : Tests G K g q) (hg : g ≤ g') (hq : q ≤ q') : Tests G K g' q' := letI := shortModel G; Draws.mono h hg hq

theorem Samples.tests' {K : α → Law β} (h : Samples K s) : Tests G (fun _ => K) (9 * s + 2 ^ 9 * len β) s :=
  letI := shortModel G; h.draws

theorem Samples.tests {K : α → Law β} (h : Samples K s) (short : len α + len β ≤ s) : Tests G (fun _ => K) (2 ^ 11 * s) s :=
  h.tests'.mono (by exact_mod_cast (by omega : 9 * s + 2 ^ 9 * len β ≤ 2 ^ 11 * s)) le_rfl

theorem Tests.skip (γ : Type) [Bits γ] (h : Tests G K g q) : Tests G (fun H (x : γ × α) => K H x.2) g q :=
  letI := shortModel G; Draws.ignore h (Selects.snd (α := γ) (β := α))

theorem Tests.bind {K' : Hash → α × β → Law γ} (h : Tests G K g q) (h' : Tests G K' g' q') :
    Tests G (fun H x => (K H x).bind fun y => K' H (x, y)) (g + g') (q + q') := letI := shortModel G; Draws.bind h h'

end

/-! ## Building a solver -/
section
variable {K : LongHash → α → Law β}

theorem Quantum.nonneg : Quantum G K T → 0 ≤ T
  | ⟨_, _, h, size⟩ => by letI := longModel G; linarith [h.nonneg.1, h.nonneg.2]

theorem Quantum.mono : Quantum G K T → T ≤ T' → Quantum G K T'
  | ⟨g, q, h, size⟩, le => ⟨g, q, h, size.trans le⟩

theorem Quantum.congr {K' : LongHash → α → Law β} (h : Quantum G K T) (e : ∀ H x, K H x = K' H x) : Quantum G K' T :=
  funext₂ e ▸ h

theorem Samples.quantum {K : α → Law β} (h : Samples K s) (short : len α + len β ≤ s) :
    Quantum G (fun _ => K) (2 ^ 12 * s) :=
  letI := longModel G; ⟨_, _, h.draws, by exact_mod_cast (by omega : 9 * s + 2 ^ 9 * len β + 2 ^ 10 * s ≤ 2 ^ 12 * s)⟩

theorem quantum_of_circuit {f : α → β} (h : HasCirc f s) (short : len α + len β ≤ s) : Quantum G (fun _ x => .pure (f x)) (2 ^ 12 * s) :=
  Samples.quantum ⟨0, s.zero_le, _, h.comp_proj IsProj.id.fst, fun x => .of_eq (law_const (f x)) (by positivity)⟩ short

theorem Quantum.bind {K' : LongHash → α × β → Law γ} : Quantum G K T → Quantum G K' T' →
    Quantum G (fun H x => (K H x).bind fun y => K' H (x, y)) (T + T')
  | ⟨_, _, h, size⟩, ⟨_, _, h', size'⟩ => letI := longModel G; ⟨_, _, h.bind h', by linarith⟩

theorem Quantum.ignore {f : γ → α} (hf : Selects f) : Quantum G K T → Quantum G (fun H z => K H (f z)) T
  | ⟨g, q, h, size⟩ => letI := longModel G; ⟨g, q, h.ignore hf, size⟩

theorem Quantum.andThen {K' : LongHash → β → Law γ} (h : Quantum G K T) (h' : Quantum G K' T') :
    Quantum G (fun H x => (K H x).bind (K' H)) (T + T') := h.bind (h'.ignore .snd)

/-- A subroutine, with a classical circuit before and after it. -/
theorem Quantum.call {δ : Type} [Bits δ] {before : γ → α} {after : γ × β → δ} (h : Quantum G K T) (hb : HasCirc before s)
    (ha : HasCirc after s) (short : len α + len β + len γ + len δ ≤ s) :
    Quantum G (fun H z => (K H (before z)).map fun y => after (z, y)) (T + 2 ^ 14 * s) :=
  (((quantum_of_circuit hb (by omega)).andThen h).bind (quantum_of_circuit ha (by rw [len_prod]; omega))).mono
    (by linarith [Nat.cast_nonneg (α := ℝ) s])

/-- Independent runs. -/
theorem Quantum.pi {J : Type} [Fintype J] {K : J → LongHash → α → Law β} (h : ∀ j, Quantum G (K j) T) :
    Quantum G (fun H x => Law.pi fun j => K j H x) (Fintype.card J * T) := by
  letI := longModel G
  choose g q h size using h
  refine ⟨_, _, Draws.pi h, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum fun j _ => size j).trans (by simp)

end

/-! ## The observers -/

instance : Register (Option Bool) where
  toFaithful := ⟨fun a b same => by
    have flag := congrFun same (.inl ())
    have sign := congrFun same (.inr ())
    revert flag sign
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> decide⟩

theorem abs_weight_le_one (o : Option Bool) : |weight o| ≤ 1 := by rcases o with _ | _ | _ <;> simp [weight]

/-- A sign with the mean `weight o`, from a fair coin. -/
theorem ex_getD (o : Option Bool) : ((unif (Fin 1 → Bool)).ex fun c => weight (some (o.getD (c 0)))) = weight o := by
  rw [unif_fun]
  refine (Law.ex_pi_apply (fun _ : Fin 1 => unif Bool) 0 fun c => weight (some (o.getD c))).trans ?_
  rw [ex_unif_bool]
  rcases o with _ | _ | _ <;> norm_num [weight]

/-- Quantum circuits whose bias is, for most oracles, within `T / 2⁴³¹` of a function that does not depend on the oracle. -/
def observers (G : GateSet) : Observers where
  Bias φ T := (∀ x, |φ x| ≤ 1) ∧ ∃ K : LongHash → _ → Law Bool, Quantum G K T ∧
    Mostly fun H => ∀ x, |((K H x).ex fun b => weight (some b)) - φ x| ≤ T / 2 ^ 431
  abs_le h := h.1
  mono := fun ⟨bounded, K, h, near⟩ le => ⟨bounded, K, h.mono le, near.mono fun _ near x => (near x).trans (by gcongr)⟩
  signed := by
    rintro α β _ _ φ T S s ⟨bounded, K, h, near⟩ samples short
    have flip : Samples (fun y : (Option Bool × Bool) => law fun c : Fin 1 → Bool => (y.1.map (xor y.2)).getD (c 0)) 72 :=
      ⟨1, by omega, _, (HasCirc.table fun z : (Option Bool × Bool) × (Fin 1 → Bool) => (z.1.1.map (xor z.1.2)).getD (z.2 0)).mono
        (by simp [len_prod, len_answer, len_bool, len_fun]), fun _ => .of_eq rfl (by positivity)⟩
    have draw : Quantum G (fun _ => S) (2 ^ 12 * (s + 1)) := letI := longModel G; ⟨_, _, samples.draws, by
      rw [len_prod, len_answer]; exact_mod_cast (by omega : 9 * s + 2 ^ 9 * (len β + 2) + 2 ^ 10 * s ≤ 2 ^ 12 * (s + 1))⟩
    have s0 := Nat.cast_nonneg (α := ℝ) s
    refine ⟨fun x => Law.abs_ex_le_const _ fun y => ?_, _, (draw.andThen ((h.ignore .fst).bind
      ((flip.quantum (by simp [len_prod, len_answer, len_bool])).ignore (f := fun z => (z.1.2, z.2))
        ⟨Sum.map .inr id, by rintro (a | a) (b | b) e <;> cases e <;> rfl, by rintro (j | j) _ <;> rfl⟩))).mono (by push_cast; linarith),
      near.mono fun H near x => Law.abs_ex_sub_le_const (S x) fun y => ?_⟩
    · rw [abs_mul]; exact mul_le_one₀ (abs_weight_le_one _) (abs_nonneg _) (bounded _)
    have product (b : Bool) : weight (y.2.map (xor b)) = weight y.2 * weight (some b) := by
      rcases y.2 with _ | _ | _ <;> cases b <;> norm_num [weight]
    simp only [Law.ex_bind, ex_law, ex_getD, product, Law.ex_const_mul, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_weight_le_one _)).trans
      ((near y.1).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))

set_option exponentiation.threshold 3000 in
/-- The circuit behind an observer. -/
theorem exists_gives {φ : α → ℝ} (h : (observers G).Bias φ T) : letI := longModel G
    ∃ (R : LongHash → Raw α → Law Bool) (g q : ℝ), Gives g q R ∧ g + 2 ^ 10 * q ≤ T + 2 ^ 13 ∧
      Mostly fun H => ∀ x, |((R H (bits x)).ex fun b => weight (some b)) - φ x| ≤ T / 2 ^ 430 := by
  letI := longModel G
  obtain ⟨bounded, K, ⟨g, q, h, size⟩, near⟩ := h
  obtain ⟨g0, q0⟩ := h.nonneg
  obtain ⟨R, h, close⟩ := h.decode (by rw [len_bool]; omega)
  refine ⟨R, _, _, h, by linarith, near.mono fun H near x => ?_⟩
  rcases le_total T (2 ^ 431) with small | large
  · have error := (close H x).abs_ex_sub_le_mul (φ := fun b => weight (some b)) (fun _ => (abs_le.1 (abs_weight_le_one _)).1)
      fun _ => (abs_le.1 (abs_weight_le_one _)).2
    have : g * g ≤ 2 ^ 431 * T := mul_le_mul (by linarith) (by linarith) g0 (by positivity)
    exact (abs_sub_le _ _ _).trans ((add_le_add error (near x)).trans (by linarith))
  · exact (abs_sub _ _).trans (by linarith [bounded x, (R H (bits x)).abs_ex_le_const fun b => abs_weight_le_one (some b)])

end EKEX
