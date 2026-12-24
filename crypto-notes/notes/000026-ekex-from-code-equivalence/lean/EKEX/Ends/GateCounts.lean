import EKEX.Ends.Attempt
import EKEX.Ends.Listing

/-! # The classical steps of an attempt are cheap -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Complexity
variable {p : ℕ} [Modulus p] {I J K U : Type} [Coordinates I] [Coordinates J] [Coordinates K] [Coordinates U] {G : GateSet} {T : ℝ} {k : ℕ}

-- The inputs of these circuits are long tuples.
set_option synthInstance.maxSize 1024

theorem samples_up (size : Fintype.card I ≤ 2 ^ 14) : Samples (up : Code p I → _) (2 ^ 82) := by
  have likely (X : Code p I) : 1 ≤ (128 : ℕ) * (uniformOn (· ∈ X.dual)).pr fun x => 2 * X.dim + 140 ≤ Fintype.card I → x ⬝ᵥ x = 0 := by
    by_cases long : 2 * X.dim + 140 ≤ Fintype.card I
    case neg => rw [Law.pr_eq_one _ fun _ k => absurd k long]; norm_num
    have q := p_pos (p := p)
    rw [pr_uniformOn ⟨0, zero_mem _⟩, num_mem, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have a := (num_isotropic (X := X) (by omega)).1.trans (num_mono (Q := Addable X) fun _ k => ⟨k.1, fun _ => k.2.1⟩)
    have b := div_le_div_of_nonneg_left (pow_pos q X.dual.dim).le q (show (p : ℝ) ≤ 64 by exact_mod_cast (Modulus.small (p := p)).le)
    unfold Addable at a; push_cast; linarith [pow_pos q X.dual.dim]
  have draw : Samples (fun X : Code p I => uniformOn (Addable X)) (2 ^ 81) :=
    ((Samples.cond (s := 2 ^ 61) (t := 2 ^ 60) (l := 2 ^ 20) 128 likely (by circuit) (by circuit) (by circuit)).mono (by norm_num)).congr
      fun X => (cond_uniformOn (exists_addable X)).symm
  exact (draw.map (t := 2 ^ 70) (f := fun X x => X ⊔ line x) (by circuit [line])).mono (by norm_num)

theorem samples_pose {d t : ℕ} (size : Fintype.card I ≤ 2 ^ 14) (few : d + t ≤ 100) : Samples (pose d t : Code p I → _) (2 ^ 90) := by
  have again {κ : Code p I → Law (Code p I)} (step : Samples κ (2 ^ 82)) (n : ℕ) : Samples (fun X => (Law.pure X).steps κ n) (n * 2 ^ 82) := by
    induction n with
    | zero => exact (Samples.pure Circuit.input).mono (Nat.zero_le _)
    | succ n ih => exact (ih.bind (L := fun _ => κ) (step.after _ Circuit.snd)).mono (by omega)
  have last : Samples (crown : Code p I → _) (2 ^ 82 + 2 ^ 70) := (samples_up size).prod (by clear again; circuit)
  exact (((again (κ := down) (by clear again last; unfold down; circuit [line]) d).bind (L := fun _ Y => (Law.pure Y).steps up t)
    ((again (samples_up size) t).after _ Circuit.snd)).bind (L := fun _ => crown) (last.after _ Circuit.snd)).mono (by omega)

theorem quantum_shuffled {β : Type} [Bits β] {A : LongHash → Code p I → Law β} {suggested : Code p I → β → ZMod p → I → ZMod p}
    {P : (I → ZMod p) → Prop} (cost : Quantum G A T) (size : Fintype.card I ≤ 2 ^ 14) (few : k ≤ 1000) (short : len β ≤ 2 ^ 40)
    (suggest : HasCirc (fun x : Code p I × β × ZMod p => suggested x.1 x.2.1 x.2.2) (2 ^ 67)) (testing : HasCirc (fun z => P z) (2 ^ 70)) :
    Quantum G (fun H (x : Code p I × (Fin k → I → ZMod p)) => (unif (Equiv.Perm I)).bind fun π => (A H (x.1.restrict π)).map fun o =>
      pick (fun c => P (suggested (x.1.restrict π) o c) ∧ suggested (x.1.restrict π) o c ∘ π.symm ∈ x.1.dual ∧
        New x.2 (suggested (x.1.restrict π) o c ∘ π.symm)) (fun c => some (suggested (x.1.restrict π) o c ∘ π.symm)) none) (T + 2 ^ 115) := by
  have shuffles : Samples (fun _ : Code p I × (Fin k → I → ZMod p) => unif (Equiv.Perm I)) (2 ^ 100) := by circuit
  have each (c : ZMod p) : HasCirc (fun x : ((Code p I × (Fin k → I → ZMod p)) × Equiv.Perm I) × β =>
      (x.1, suggested (x.1.1.1.restrict x.1.2) x.2 c)) (2 ^ 70) := by circuit
  have test : HasCirc (fun x : ((Code p I × (Fin k → I → ZMod p)) × Equiv.Perm I) × (I → ZMod p) =>
      P x.2 ∧ x.2 ∘ x.1.2.symm ∈ x.1.1.1.dual ∧ New x.1.1.2 (x.2 ∘ x.1.2.symm)) (2 ^ 85) := by circuit [New]
  have value : HasCirc (fun x : ((Code p I × (Fin k → I → ZMod p)) × Equiv.Perm I) × (I → ZMod p) => some (x.2 ∘ x.1.2.symm)) (2 ^ 85) := by
    circuit
  have picks := circuit_pick (n := 64) none ((ZMod.card p).trans_le Modulus.small.le) (by circuit) (fun c => Circuit.after test _ (each c))
    fun c => Circuit.after value _ (each c)
  have calls := cost.call (s := 2 ^ 100) (before := fun x : (Code p I × (Fin k → I → ZMod p)) × Equiv.Perm I => x.1.1.restrict x.2)
    (by circuit) (picks.mono (by norm_num)) (by circuit)
  exact ((shuffles.quantum (by circuit)).bind calls).mono (by push_cast; linarith only)

theorem circuit_candidate (size : Fintype.card (J ⊕ (K ⊕ U)) ≤ 2 ^ 14) :
    HasCirc (fun x : Code p (J ⊕ (K ⊕ U)) × Exchange p K U × ZMod p => candidate x.1 x.2.1 x.2.2) (2 ^ 67) := by
  obtain ⟨_, _, _⟩ : Fintype.card J ≤ 2 ^ 14 ∧ Fintype.card K ≤ 2 ^ 14 ∧ Fintype.card U ≤ 2 ^ 14 := by
    simp only [Fintype.card_sum] at size; omega
  have mend := circuit_correction (p := p) size
  circuit [candidate]

theorem quantum_shortened {β : Type} [Bits β] {A : LongHash → Code p I → Law β} (cost : Quantum G A T) (size : Fintype.card (J ⊕ I) ≤ 2 ^ 14)
    (short : len β ≤ 2 ^ 40) : Quantum G (fun H (Y : Code p (J ⊕ I)) => A H (shortened Y)) (T + 2 ^ 114) := by
  obtain ⟨_, _⟩ : Fintype.card J ≤ 2 ^ 14 ∧ Fintype.card I ≤ 2 ^ 14 := by simp only [Fintype.card_sum] at size; omega
  have through_duals (Y : Code p (J ⊕ I)) : shortened Y = dual (Y.dual.restrict Sum.inr) := by
    ext x; rw [mem_shortened, mem_iff_forall_dual]
    have dot (y : J ⊕ I → ZMod p) : y ⬝ᵥ Sum.elim (0 : J → ZMod p) x = (y ∘ Sum.inr) ⬝ᵥ x := by simp [dotProduct, Fintype.sum_sum_type]
    exact ⟨fun all _ m => let ⟨y, k, e⟩ := mem_restrict.1 m; e ▸ (dot y).symm.trans (all y k),
      fun all y k => (dot y).trans (all _ (mem_restrict.2 ⟨y, k, rfl⟩))⟩
  exact (cost.call (s := 2 ^ 100) (before := fun Y : Code p (J ⊕ I) => shortened Y) (by circuit [through_duals])
    (Circuit.snd.mono (Nat.zero_le _)) (by circuit)).mono (by push_cast; linarith only)

theorem Search.quantum_ask {S : Search p J K U} {Λ : LongHash → Commitment p (K ⊕ U) → Law (K ⊕ U → ZMod p)} (cost : Quantum G Λ T)
    (size : Fintype.card (K ⊕ U) ≤ 2 ^ 14) (steps : S.d + S.t ≤ 100) (guessing : Samples (fun _ : Unit => S.marks) (2 ^ 90)) :
    Quantum G (fun H => S.ask (Λ H)) (T + 2 ^ 115) ∧ len (Exchange p K U) ≤ 2 ^ 40 := by
  obtain ⟨_, _⟩ : Fintype.card K ≤ 2 ^ 14 ∧ Fintype.card U ≤ 2 ^ 14 := by simp only [Fintype.card_sum] at size; omega
  have calls := cost.call (s := 2 ^ 100)
    (before := fun x : Code p (K ⊕ U) × (Code p (K ⊕ U) × (K ⊕ U → ZMod p)) × (K → ZMod p) => commit x.2.1.1 (x.2.1.2 - Sum.elim x.2.2 0))
    (after := fun x => (x.1.2.1, x.1.2.2, x.2)) (by circuit) (by circuit) (by circuit)
  have draw : Samples (fun X : Code p (K ⊕ U) => (pose S.d S.t X).prod S.marks) (2 ^ 100) :=
    ((samples_pose size steps).prod (guessing.after _ (Circuit.const ()))).mono (by norm_num)
  exact ⟨((draw.quantum (by circuit)).bind calls).mono (by push_cast; linarith only), by circuit⟩

end EKEX.Ends
