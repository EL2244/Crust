import KRW.Certificates.Quadratic
import KRW.Certificates.Circuits
import Shared.Complexity.Circuit.Gates

/-!
# Quadratic equations are NP-complete

A nondeterministic circuit becomes a quadratic system with an unknown for each wire and an equation for each gate. A shallow
formula can check a solution. So nondeterministic formulas, nondeterministic circuits and quadratic systems are equivalent.
-/

noncomputable section

namespace KRW

open Complexity Matrix

variable {α V : Type} [Bits α] [Fintype V] {p : α → Prop}

@[simp] theorem form_add (K K' : Matrix V V F2) (z : V → F2) : form (K + K') z = form K z + form K' z := by
  simp [form, add_mulVec]

@[simp] theorem form_smul (c : F2) (K : Matrix V V F2) (z : V → F2) : form (c • K) z = c * form K z := by
  rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [form]

theorem exists_form_eq_mul (a b : V) : ∃ K : Matrix V V F2, ∀ z, form K z = z a * z b := by
  classical
  exact ⟨vecMulVec (Pi.single a 1) (Pi.single b 1), fun z => by simp [form, dotProduct_mulVec, vecMul_vecMulVec]⟩

/-- The condition `E` is one homogeneous quadratic equation, given that the unknown `o` stands for 1. -/
def IsEquation (o : V) (E : α → (V → F2) → Prop) : Prop :=
  ∃ K : α → Matrix V V F2, Measure.depth.Computes 0 K ∧ ∀ x z, z o = 1 → (form (K x) z = 0 ↔ E x z)

theorem isEquation_input (o w : V) (i : Idx α) : IsEquation o fun (x : α) z => z w = bit i x := by
  choose X hX using exists_form_eq_mul (V := V)
  have proj : IsProj fun x : α => bit i x • X o o := isProj_matrix fun r c => by
    simpa only [Matrix.smul_apply, smul_eq_mul, mul_comm] using ((IsProj.id (α := α)).bit i).const_mul (X o o r c)
  refine ⟨_, (Measure.Computes.proj proj).add_const (X w o), fun x z one => ?_⟩
  simp only [form_add, form_smul, hX, one, mul_one]
  exact LinearBits.add_eq_zero.trans eq_comm

theorem isEquation_gate (o w a b : V) (op : F2 → F2 → F2) : IsEquation o fun (_ : α) z => z w = op (z a) (z b) := by
  choose X hX using exists_form_eq_mul (V := V)
  refine ⟨_, .const le_rfl (X w o + op 0 0 • X o o + (op 0 0 + op 1 0) • X a o + (op 0 0 + op 0 1) • X b o +
    (op 0 0 + op 0 1 + op 1 0 + op 1 1) • X a b), fun x z one => ?_⟩
  simp only [form_add, form_smul, hX, one]
  rcases F2.eq_zero_or_one (z a) with ha | ha <;> rcases F2.eq_zero_or_one (z b) with hb | hb <;> rw [ha, hb] <;>
    generalize z w = c, op 0 0 = c₀, op 0 1 = c₁, op 1 0 = c₂, op 1 1 = c₃ <;> revert c c₀ c₁ c₂ c₃ <;> decide

theorem exists_system {H : Type} [Fintype H] (o : V) (E : H → α → (V → F2) → Prop) (h : ∀ i, IsEquation o (E i)) :
    ∃ Q : QuadraticSystem α, Q.size = Fintype.card V + Fintype.card H ∧
      ∀ x, (∃ z, Q.IsSolution x z) ↔ ∃ z, z o = 1 ∧ ∀ i, E i x z := by
  classical
  choose K cheap hK using h
  refine ⟨⟨V, H, Pi.single o 1, fun x i => K i x, .pi le_rfl cheap⟩, rfl, fun x => exists_congr fun (z : V → F2) => ?_⟩
  change z ⬝ᵥ Pi.single o 1 = 1 ∧ (∀ i, form (K i x) z = 0) ↔ _
  rw [dotProduct_single, mul_one]
  exact and_congr_right fun one => forall_congr' fun i => hK i x z one

/-- The equations say that the inputs are right, that every gate is right, and that the output is 1. -/
theorem exists_system_of_gates {κ : Type} [Fintype κ] {s : ℕ} (C : Gates (Idx α ⊕ κ) Unit s) :
    ∃ Q : QuadraticSystem α, Q.size = 2 * len α + Fintype.card κ + 2 * s + 3 ∧
      ∀ x, (∃ z, Q.IsSolution x z) ↔ ∃ w, C.run (Sum.elim (bits x) w) () = 1 := by
  let seen (g : Fin s) (v : (Idx α ⊕ κ) ⊕ F2 ⊕ Fin s) (c : F2) : F2 := Gates.read (fun _ => c) (fun _ => c) g v
  have seen_eq (z : (Idx α ⊕ κ) ⊕ F2 ⊕ Fin s → F2) (g v) :
      seen g v (z v) = Gates.read (fun i => z (.inl i)) (fun g => z (.inr (.inr g))) g v := by rcases v with _ | _ | _ <;> rfl
  have out_eq (z : (Idx α ⊕ κ) ⊕ F2 ⊕ Fin s → F2) (v : (Idx α ⊕ κ) ⊕ F2 ⊕ Fin s) :
      v.elim (fun _ => z v) (Sum.elim id fun _ => z v) =
        v.elim (fun i => z (.inl i)) (Sum.elim id fun g => z (.inr (.inr g))) := by
    rcases v with _ | _ | _ <;> rfl
  obtain ⟨Q, size, hQ⟩ := exists_system (α := α) (V := (Idx α ⊕ κ) ⊕ F2 ⊕ Fin s) (H := Idx α ⊕ Fin s ⊕ Unit) (.inr (.inl 1))
    (Sum.elim (fun i x z => z (.inl (.inl i)) = bit i x) (Sum.elim
      (fun g _ z => z (.inr (.inr g)) = C.op g (seen g (C.left g) (z (C.left g))) (seen g (C.right g) (z (C.right g))))
      fun _ _ z => z (.inr (.inl 1)) = (C.out ()).elim (fun _ => z (C.out ())) (Sum.elim id fun _ => z (C.out ())))) (by
      rintro (i | g | _)
      · exact isEquation_input _ _ i
      · exact isEquation_gate _ _ (C.left g) (C.right g) fun a b => C.op g (seen g (C.left g) a) (seen g (C.right g) b)
      · exact isEquation_gate _ _ (C.out ()) (C.out ()) fun a _ => (C.out ()).elim (fun _ => a) (Sum.elim id fun _ => a))
  refine ⟨Q, size.trans (by simp [card_idx]; omega), fun x => (hQ x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨z, one, h⟩
    have inputs : Sum.elim (bits x) (fun j => z (.inl (.inr j))) = fun i => z (.inl i) := by
      funext i
      rcases i with i | j
      exacts [Eq.symm (h (.inl i)), rfl]
    have gates : C.value (fun i => z (.inl i)) = fun g => z (.inr (.inr g)) :=
      Gates.value_unique _ _ fun g => by simpa only [Sum.elim_inl, Sum.elim_inr, seen_eq] using h (.inr (.inl g))
    refine ⟨fun j => z (.inl (.inr j)), ?_⟩
    rw [inputs, Gates.run_apply, gates, ← out_eq]
    exact Eq.trans (Eq.symm (h (.inr (.inr ())))) one
  · rintro ⟨w, accepts⟩
    let z := Sum.elim (Sum.elim (bits x) w) (Sum.elim id (C.value (Sum.elim (bits x) w)))
    refine ⟨z, rfl, ?_⟩
    rintro (i | g | _)
    · exact rfl
    · exact (Gates.value_eq C _ g).trans (congrArg₂ _ (seen_eq z g _).symm (seen_eq z g _).symm)
    · exact ((out_eq z _).trans accepts).symm

theorem exists_system_of_circuit {n k : ℕ} {V : α × (Fin n → Bool) → Bool} (h : HasCirc V (2 ^ k)) (hα : len α ≤ 2 ^ k)
    (hn : n ≤ 2 ^ k) : ∃ Q : QuadraticSystem α, Q.size ≤ 2 ^ (k + 3) ∧ ∀ x, (∃ z, Q.IsSolution x z) ↔ ∃ w, V (x, w) = true := by
  obtain ⟨C, hC⟩ := hasCirc_iff_gates.1 h
  obtain ⟨Q, size, hQ⟩ := exists_system_of_gates (α := α) (κ := Idx (Fin n → Bool)) C
  have run (x : α) (w : Fin n → Bool) : C.run (Sum.elim (bits x) (bits w)) () = toF2 (V (x, w)) :=
    (congrArg (C.run · ()) (funext (by rintro (_ | _) <;> rfl))).trans (congrFun (hC (x, w)) ())
  have pos := Nat.two_pow_pos k
  refine ⟨Q, by rw [size, card_idx, pow_add]; simp; omega, fun x => (hQ x).trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨w, hw⟩ => ?_⟩⟩
  · obtain ⟨w, rfl⟩ : ∃ w : Fin n → Bool, bits w = y := ⟨fun j => y ⟨j, ()⟩ = 1, funext fun j => toF2_decide (y j)⟩
    exact ⟨w, toF2_eq_one.1 ((run x w).symm.trans hy)⟩
  · exact ⟨bits w, (run x w).trans (toF2_eq_one.2 hw)⟩

theorem Certifiable.exists_system {k : ℕ} (h : Certifiable k p) (hα : len α ≤ 2 ^ k) :
    ∃ Q : QuadraticSystem α, Q.size ≤ 2 ^ (k + 3) ∧ ∀ x, (∃ z, Q.IsSolution x z) ↔ p x := by
  obtain ⟨n, hn, V, circuit, e⟩ := h.exists_circuit
  simpa only [e] using exists_system_of_circuit circuit hα hn

theorem QuadraticSystem.certifiable (Q : QuadraticSystem α) {b : ℝ} (hb : lg Q.size ≤ b) :
    Certifiable (5 * b + 8) fun x => ∃ z, Q.IsSolution x z := by
  have b0 := (lg_nonneg _).trans hb
  have hV := Q.lg_unknown_le.trans hb
  have z : Measure.depth.Computes 0 fun x : α × (Q.Unknown → F2) => x.2 := .proj
  have K := Q.computes_coeff.comp_proj fun x : α × (Q.Unknown → F2) => x.1
  have unit := (z.dotProduct hV (.const le_rfl Q.unit)).eq_one
  have forms (h) := Measure.Computes.dotProduct hV (z.mono (by linarith)) ((K.apply h).mulVec hV z)
  have vanish := Measure.Decides.all (by linarith) (Q.lg_equation_le.trans hb) fun h => (forms h).eq_one.not
  exact ((Certifiable.of_witness (Measure.Decides.and (unit.mono (by linarith)) vanish)).mono (by linarith)).congr fun x => by
    simp only [IsSolution, Solves, form, ← F2.ne_one_iff]

theorem certifiable_of_circuit {n k : ℕ} {V : α × (Fin n → Bool) → Bool} (h : HasCirc V (2 ^ k)) (hα : len α ≤ 2 ^ k)
    (hn : n ≤ 2 ^ k) : Certifiable (5 * k + 23) fun x => ∃ w, V (x, w) = true := by
  obtain ⟨Q, size, hQ⟩ := exists_system_of_circuit h hα hn
  exact ((Q.certifiable (lg_le_natCast_iff.2 size)).mono (by push_cast; linarith)).congr hQ

end KRW
