import CircuitMinimization.Sums.LocalSums.Stage

/-! # The message of a stage can be garbled

It is a linear combination of the indicators of single bits and of cells, and of the products of the latter with the weights. The secret
positions disappear into the coefficients. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Stage
open Pke Finset
open Pke.Kdm (Str)
open CircuitMinimization.Sums.Garbling

/-- F is a linear combination of the functions φ. -/
def InSpan {W ι A : Type} [Fintype ι] [AddCommGroup A] (φ : W → ι → F2) (F : W → A) : Prop :=
  ∃ c : ι → A, ∀ x, ∑ i, when (φ x i) (c i) = F x

namespace InSpan
variable {W ι J A B : Type} [Fintype ι] [AddCommGroup A] [AddCommGroup B] {φ : W → ι → F2}

theorem congr {F G : W → A} (h : InSpan φ F) (same : ∀ x, F x = G x) : InSpan φ G := funext same ▸ h

theorem single (i : ι) (a : A) : InSpan φ fun x => when (φ x i) a := by
  classical
  refine ⟨fun j => if j = i then a else 0, fun x => (sum_eq_single_of_mem i (mem_univ _) fun j _ other => ?_).trans (by simp)⟩
  simp [when, other]

theorem add {F G : W → A} (hF : InSpan φ F) (hG : InSpan φ G) : InSpan φ fun x => F x + G x := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨fun i => c i + d i, fun x => Eq.trans ?_ (sum_add_distrib.trans (congrArg₂ (· + ·) (hc x) (hd x)))⟩
  exact sum_congr rfl fun i _ => by rcases F2.eq_zero_or_one (φ x i) with h | h <;> simp [h]

theorem sum (T : Finset J) {F : J → W → A} (h : ∀ j, InSpan φ (F j)) : InSpan φ fun x => ∑ j ∈ T, F j x := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨fun _ => 0, fun x => by simp [when]⟩
  | cons j T new ih => exact ((h j).add ih).congr fun x => by rw [sum_cons]

theorem pi {F : W → J → A} (h : ∀ j, InSpan φ fun x => F x j) : InSpan φ F := by
  choose c hc using h
  refine ⟨fun i j => c j i, fun x => funext fun j => Eq.trans ?_ (hc j x)⟩
  rw [Finset.sum_apply]
  exact sum_congr rfl fun i _ => by rcases F2.eq_zero_or_one (φ x i) with h | h <;> simp [h]

theorem pair {F : W → A} {G : W → B} (hF : InSpan φ F) (hG : InSpan φ G) : InSpan φ fun x => (F x, G x) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨fun i => (c i, d i), fun x => Prod.ext (Eq.trans ?_ (hc x)) (Eq.trans ?_ (hd x))⟩
  · rw [Prod.fst_sum]
    exact sum_congr rfl fun i _ => apply_ite Prod.fst ..
  · rw [Prod.snd_sum]
    exact sum_congr rfl fun i _ => apply_ite Prod.snd ..

/-- A lookup in a secret table, times a public bit m. -/
theorem lookup [Fintype J] (view : W → J) (m : W → F2) (i : J → ι) (hit : ∀ x, φ x (i (view x)) = m x)
    (miss : ∀ x k, view x ≠ k → φ x (i k) = 0) (T : J → A) : InSpan φ fun x => when (m x) (T (view x)) :=
  (sum univ fun k => single (i k) (T k)).congr fun x =>
    (sum_eq_single_of_mem (view x) (mem_univ _) fun k _ other => by rw [miss x k other.symm, when_zero]).trans (by rw [hit])

end InSpan

variable {C : Cipher} {D : Type} [Fintype D] {positions cellLength sums y cost n b w : ℕ} (H : Shares C D positions cellLength sums y)

instance : Fintype H.Cell := Fintype.ofFinite _
instance : DecidableEq H.Cell := Classical.decEq _

def tests (x : H.X → F2) : (H.X × F2) ⊕ (H.Θ × H.Cell × Option H.U) → F2 :=
  Sum.elim (fun j => if x j.1 = j.2 then 1 else 0) fun j => (if H.cell x j.1 = j.2.1 then 1 else 0) * j.2.2.elim 1 (H.weight x)

theorem circ_tests (large : 24 ≤ y) (hp : positions ≤ y) (ha : 2 ^ cellLength ≤ y) :
    HasCirc (tests H) (y ^ 6) ∧ Fintype.card ((H.X × F2) ⊕ (H.Θ × H.Cell × Option H.U)) ≤ y ^ 6 := by
  have hX := H.few_bits
  have hU := H.few_weights
  have hΘ := H.few_positions.trans hp
  have hC : Fintype.card H.Cell ≤ y := card_le_two_pow_len.trans ((Nat.pow_le_pow_right two_pos H.short_cells).trans ha)
  have hC' : len H.Cell ≤ y := H.short_cells.trans (Nat.lt_two_pow_self.le.trans ha)
  have bits : HasCirc (fun (x : H.X → F2) (j : H.X × F2) => if x j.1 = j.2 then (1 : F2) else 0) _ :=
    .pi_const fun j => (hasCirc_eq_const j.2).comp (wires fun x : H.X → F2 => x j.1)
  have cells : HasCirc (fun (x : H.X → F2) (j : H.Θ × H.Cell × Option H.U) =>
      (if H.cell x j.1 = j.2.1 then (1 : F2) else 0) * j.2.2.elim 1 (H.weight x)) _ :=
    .pi_const fun j => ((hasCirc_eq_const j.2.1).comp ((IsProj.apply j.1).comp_circ H.cell_circuit)).mul
      ((IsProj.elim j.2.2 (.const 1) .id).comp_circ H.weight_circuit)
  refine ⟨((IsProj.id.fst.sumElim IsProj.id.snd).comp_circ (bits.prodMk cells)).mono ?_, ?_⟩
  all_goals count_bits; monomial_bound large

theorem message_in_span {S : LocalSum C H.Θ cost n b w} (ρ : Secrets S) : InSpan (tests H) (message ρ) := by
  have cell {A : Type} [AddCommGroup A] (θ : H.Θ) (u : Option H.U) (T : H.Cell → A) :
      InSpan (tests H) fun x => when (u.elim 1 (H.weight x)) (T (H.cell x θ)) :=
    .lookup (H.cell · θ) _ (fun k => .inr (θ, k, u)) (fun x => by simp [tests]) (fun x k other => by simp [tests, other]) T
  refine .pair (.pi ?_) (.pi fun e => .add ?_ (.sum univ fun u => ?_))
  · rintro (a | ⟨e, j⟩)
    · exact (InSpan.lookup (φ := tests H) (· a) (fun _ => 1) (fun b => .inl (a, b)) (fun x => by simp [tests])
        (fun x k other => by simp [tests, other]) (ρ.1.1 (.inl a))).congr fun x => when_one _
    · exact (cell (position ρ.1.2 e) none fun k => ρ.1.1 (.inr (e, j)) (bit j (k + ρ.2.1 e))).congr fun x => when_one _
  · exact (cell (position ρ.1.2 e) none fun _ => oldWord ρ.1.2 e 0).congr fun x => when_one _
  · exact cell (position ρ.1.2 e) (some u) fun k => ρ.2.2 e (k + ρ.2.1 e) u

end CircuitMinimization.Sums.Stage
