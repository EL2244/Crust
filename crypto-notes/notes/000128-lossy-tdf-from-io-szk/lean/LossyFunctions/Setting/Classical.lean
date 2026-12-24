import LossyFunctions.Hybrids.Hardness
import LossyFunctions.Hybrids.Pseudorandom
import LossyFunctions.Setting.Obfuscation
import LossyFunctions.Setting.Permutations
import LossyFunctions.Setting.Passage

/-!
# The assumptions, against Boolean circuits
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

theorem hasRandomCirc_law {X Y R : Type} [Bits X] [Bits Y] [Bits R] [Coins R] {f : X → Law Y} {S : ℕ} (g : X × R → Y)
    (hg : HasCirc g S) (short : len R ≤ S) (same : ∀ x, f x = law fun ρ => g (x, ρ)) : HasRandomCirc f S :=
  ⟨len R, short, fun p => g (p.1, ofStr p.2), hg.comp_proj (.prodMk (.fst .id) (isProj_ofStr.comp (.snd .id))),
    fun x => (same x).trans (law_comp law_ofStr fun ρ => g (x, ρ)).symm⟩

/-- However the two programs are written as circuits, their obfuscations with random keys are indistinguishable. -/
def PerfectObfuscator.Confuses (O : PerfectObfuscator) (size : ℕ) {K : Type} [Finite K] [Nonempty K] {a b : ℕ}
    (g g' : K → Str a → Str b) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ C C' : K → Gates (Fin size) (Fin size) size, (∀ k, (C k).run = widen size (g k)) → (∀ k, (C' k).run = widen size (g' k)) →
    ((unif K).bind fun k => (O.scheme size).obf (C k)) ≈[S, ε] (unif K).bind fun k => (O.scheme size).obf (C' k)

namespace Circuits
variable [Regime] {u : Scale}

/-- Randomized Boolean circuits of size `poly(T)`. -/
scoped instance attackers : Attackers where
  Feasible {X Y} _ _ A := Short ⊤ X ∧ Short ⊤ Y ∧ ∃ p, Poly ⊤ p ∧ ∀* i, HasRandomCirc (A i) (p i)
  short h := ⟨h.1, h.2.1⟩
  circuit h := by
    obtain ⟨p, hp, circuit⟩ := h.circuit
    exact ⟨h.dom.left, h.cod, _, hp.add h.dom.right.length, circuit.mono fun i circuit =>
      ⟨_, Nat.le_add_left _ _, _, circuit.mono (Nat.le_add_right _ _), fun _ => rfl⟩⟩
  comp hA hf := by
    obtain ⟨⟨-, hZ, p, hp, random⟩, q, hq, circuit⟩ := And.intro hA hf.circuit
    refine ⟨hf.dom, hZ, _, hp.add hq, ?_⟩
    filter_upwards [random, circuit] with i ⟨r, le, g, hg, same⟩ circuit
    exact ⟨r, le.trans (Nat.le_add_right _ _), _,
      hg.comp ((circuit.comp_proj (.fst .id)).prodMk (t := 0) (IsProj.snd .id).hasCirc), fun x => same _⟩
  bind {X _ _} _ _ _ _ _ _ _ _ hA hB := by
    obtain ⟨⟨hX, -, p, hp, first⟩, -, hZ, q, hq, second⟩ := And.intro hA hB
    refine ⟨hX, hZ, _, hq.add hp, ?_⟩
    filter_upwards [first, second] with i ⟨r, le, g, hg, same⟩ ⟨r', le', g', hg', same'⟩
    refine hasRandomCirc_law (fun z : X i × Str r × Str r' => g' ((z.1, g (z.1, z.2.1)), z.2.2))
      ((hg'.comp (.prodMk (t := 0) (.prodMk (s := 0) (IsProj.fst .id).hasCirc (hg.comp_proj (.prodMk (.fst .id) (.fst (.snd .id)))))
        (IsProj.snd (.snd .id)).hasCirc)).mono (by omega)) (by simp; omega) fun x => ?_
    simp only [same, same', law_bind]
    exact (law_prod fun z : Str r × Str r' => g' ((x, g (x, z.1)), z.2)).symm
  iid {X _} _ _ _ _ _ m hA hm := by
    obtain ⟨hX, hY, p, hp, random⟩ := hA
    refine ⟨hX, .tuple hm hY, _, hm.mul hp, ?_⟩
    filter_upwards [random] with i ⟨r, le, g, hg, same⟩
    refine hasRandomCirc_law (fun (z : X i × (Fin (m i) → Str r)) j => g (z.1, z.2 j))
      ((HasCirc.pi_const fun j => hg.comp_proj (f := fun z : X i × (Fin (m i) → Str r) => (z.1, z.2 j)) (by fun_prop)).mono (by simp))
      (by simpa using Nat.mul_le_mul_left (m i) le) fun x => ?_
    rw [same]
    exact (law_pi_eq_pi fun (_ : Fin (m i)) ρ => g (x, ρ)).symm

/-- Coins do not help a distinguisher. -/
theorem hidden_of_indist {s : Scale} {X : Index → Type} [∀ i, Bits (X i)] {μ ν : ∀ i, Law (X i)}
    (h : ∀ f, Exp s f → ∀* i, μ i ≈[f i, 1 / (f i + 1)] ν i) : Hidden s μ ν := by
  intro A ⟨_, _, p, hp, random⟩ f hf
  filter_upwards [h _ (hf.add (.of_poly hp)), random] with i h random
  have := h.bind_random (S' := 0) random (by omega) (fun b => F2.ofBool b) (IsProj.ofBool .id).hasCirc
  simp only [F2.ofBool_eq_one] at this
  refine (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans ?_
  rw [mul_one_div, div_le_one (by positivity)]
  exact_mod_cast (by omega : f i ≤ f i + p i + 1)

theorem indist_of_alike (s : Scale) {X : Index → Type} [∀ i, Bits (X i)] [∀ i, Data (X i)] {μ ν : ∀ i, Law (X i)} (hX : Short ⊤ X)
    (h : ∀ φ : ∀ i, X i → ℝ, Estimable s φ → Alike (fun i => (μ i).ex (φ i)) fun i => (ν i).ex (φ i)) :
    ∀* i, μ i ≈[T i, 1 / T i] ν i := by
  unfold Indist
  refine uniformly (X := fun i => X i → F2) fun D hD => ?_
  have hD : Small ⊤ D := ⟨hX, .const, _, .scale le_rfl, hD⟩
  filter_upwards [(h (fun i x => if D i x = 1 then 1 else 0) (.indicator (by small))).bound T (.scale le_rfl),
    two_le_T] with i h two
  rwa [le_div_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm, Law.pr_eq, Law.pr_eq]

/-- If no observer tells two random tables apart, then no circuit tells their obfuscations apart. -/
theorem confuses {O : PerfectObfuscator} (hO : O.Hides) {s size : Scale} (fits : s ≪ size) {K : Index → Type} [∀ i, Finite (K i)]
    [∀ i, Nonempty (K i)] {a b : Index → ℕ} (g g' : ∀ i, K i → Str (a i) → Str (b i))
    (h : ∀ F, Observer s F → Alike (fun i => (unif (K i)).ex fun k => F i (g i k)) fun i => (unif (K i)).ex fun k => F i (g' i k)) :
    ∀* i, O.Confuses (size i) (g i) (g' i) (T i) (1 / T i) := by
  have both (C C' : ∀ i, K i → Gates (Fin (size i)) (Fin (size i)) (size i))
      (runs : ∀* i, ∀ k, (C i k).run = widen (size i) (g i k)) (runs' : ∀* i, ∀ k, (C' i k).run = widen (size i) (g' i k)) :
      ∀* i, ((unif (K i)).bind fun k => (O.scheme (size i)).obf (C i k)) ≈[T i, 1 / T i]
        (unif (K i)).bind fun k => (O.scheme (size i)).obf (C' i k) := by
    refine indist_of_alike s (.tuple (.of_ptime O.ptime_length (fun i => size i) (by small)) .const) fun φ hφ => ?_
    have first := (hO.any_circuit fits (fun i => unif (K i)) C g runs hφ).alike
    have second := (hO.any_circuit fits (fun i => unif (K i)) C' g' runs' hφ).alike
    have tables := h (fun i table => (O.obfuscate (size i) table).ex (φ i)) (hO.observer fits hφ)
    exact first.trans (tables.trans second.symm)
  have all := uniformly (X := fun i => Bool → K i → Gates (Fin (size i)) (Fin (size i)) (size i))
    (P := fun i C => (∀ k, (C false k).run = widen (size i) (g i k)) ∧ ∀ k, (C true k).run = widen (size i) (g' i k))
    (Q := fun i C => ((unif (K i)).bind fun k => (O.scheme (size i)).obf (C false k)) ≈[T i, 1 / T i]
      (unif (K i)).bind fun k => (O.scheme (size i)).obf (C true k))
    fun C runs => both (C · false) (C · true) (runs.mono fun _ h => h.1) (runs.mono fun _ h => h.2)
  filter_upwards [all] with i all C C' e e'
  exact all (cond · C' C) ⟨e, e'⟩

theorem obfuscator_hides {O : PerfectObfuscator} (h : O.Secure) : O.Hides := fun {_ size} fits _ _ same => hidden_of_indist fun _ hf =>
  ((of_subexponentially (k := fun i => size i) h (fun _ _ _ _ _ h hS hε C C' e => (h C C' e).mono hS hε) fits (by simp) hf).and
    same).mono fun _ h => h.1 _ _ h.2

theorem permutations_hide {P : PermutableFamily} (h : P.Secure) : P.Hides := fun {_ k _} sk _ _ next => hidden_of_indist fun _ hf =>
  ((of_subexponentially (k := fun i => k i) h (fun _ _ _ _ _ h hS hε m le y y' e => (h m le y y' e).mono hS hε) sk (by simp) hf).and
    next).mono fun _ h => h.1 _ h.2.1 _ _ h.2.2

theorem hasGenerator (h : GeneratorExists Subexponentially) : HasGenerator := by
  obtain ⟨G, efficient, secure⟩ := h
  exact ⟨fun k st long short => ⟨fun i => G (k i), .of_efficient efficient (by ptime) (by ptime) k (by small),
    hidden_of_indist fun _ hf => of_subexponentially secure (fun _ _ _ _ _ h hS hε => Indist.mono h hS hε) st long hf⟩⟩

/-- If an attacker's probability of error is below one over the number of instances, then some choice of its coins is
right about them all. -/
theorem noAttackerSolves {α : Type} [Coded α] {Answer : ℕ → Type} [∀ s, Bits (Answer s)] {right : ∀ s, α → Answer s → Prop}
    (h : NoCircuitSolves right) (hu : u.BoundsAttacker) : NoAttackerSolves u right := by
  intro D ⟨_, _, p, ⟨e, bound⟩, random⟩
  filter_upwards [hu _ fun c => h (c * e), bound, random] with i ⟨c, polynomial, hard⟩ bound ⟨r, _, g, hg, same⟩
  obtain ⟨S, few, mem⟩ := exists_instances α (u i)
  have errs (ρ : Str r) : ∃ a ∈ S, ¬ right (u i) a (g (input (u i) a, ρ)) := by
    simpa only [mem] using hard (fun x => g (x, ρ)) ((hg.comp_proj (.prodMk .id (.const ρ))).mono
      (by rw [pow_mul]; exact bound.trans (Nat.pow_le_pow_left polynomial e)))
  obtain ⟨a, ha, worst⟩ := S.exists_max_image (fun a => (unif (Str r)).pr fun ρ => ¬ right (u i) a (g (input (u i) a, ρ)))
    ((errs 0).imp fun _ h => h.1)
  have union := (unif (Str r)).pr_exists_mem_le_card_mul S worst
  rw [Law.pr_eq_one _ errs] at union
  refine ⟨a, (mem a).1 ha, ?_⟩
  rw [same, pr_law, div_le_iff₀ (by positivity), mul_comm]
  exact union.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast few) (Law.pr_nonneg _ _))

end Circuits

end LossyFunctions
