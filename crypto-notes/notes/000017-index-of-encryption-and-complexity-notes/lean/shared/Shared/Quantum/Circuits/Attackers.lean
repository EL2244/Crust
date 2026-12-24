import Shared.Quantum.Circuits.Measuring
import Shared.Quantum.Definitions.Efficient
import Shared.Complexity.Circuit.OnBits
import Shared.Complexity.Circuit.Boolean

/-! # Quantum attackers inside classical reductions

An attacker may be run on the output of a Boolean circuit or of another attacker, and any number of times. Each run has a
copy of the advice of its own, which counts towards the size. -/

noncomputable section
namespace Shared.Quantum
open Finset Function Complexity Cryptography
variable {G G' : Set QGate} {advice : Advice} {X Y Z W : Type} [Bits X] [Bits Y] [Bits Z] [Bits W] {s t : ℕ}
  {f : X → Law Y}

theorem hasQCirc_iff [fintype : Fintype (Idx X)] [decEq : DecidableEq (Idx X)] :
    HasQCirc G advice f s ↔ ∃ g, HasQCircuit G advice g s ∧ ∀ x, g (toBools x) = (f x).map toBools := by
  obtain rfl : fintype = Fintype.ofFinite _ := Subsingleton.elim _ _
  obtain rfl : decEq = Classical.decEq _ := Subsingleton.elim _ _
  exact Iff.rfl

/-- A Boolean circuit acts on all strings, whether or not they stand for an element. -/
theorem exists_circuit_on_bools {g : X → Y} (h : HasCirc g s) :
    ∃ F : (Idx X → Bool) → Idx Y → Bool, HasCirc F s ∧ ∀ x, F (toBools x) = toBools (g x) := by
  obtain ⟨F, hF, e⟩ := h.exists_on_bits
  have same : ∀ c : F2, (if decide (c = 1) then 1 else 0) = c := by decide
  have into : IsProj fun (x : Idx X → Bool) i => (if x i then 1 else 0 : F2) := fun j => Or.inl ⟨⟨j.1, ()⟩, rfl⟩
  have back : IsProj fun (y : Idx Y → F2) j => decide (y j = 1) :=
    fun j => Or.inl ⟨⟨j.1, ()⟩, funext fun y => (same (y j.1)).symm⟩
  refine ⟨_, back.comp_circ (hF.comp_proj into), fun x => funext fun j => ?_⟩
  have bits_eq : (fun i => (if toBools x i then 1 else 0 : F2)) = bits x := funext fun i => same _
  exact congrArg (fun y : Idx Y → F2 => decide (y j = 1)) ((congrArg F bits_eq).trans (e x))

theorem _root_.Complexity.HasCirc.hasQCirc (hG : toffoliHadamard ⊆ G) {g : X → Y} (h : HasCirc g s) :
    HasQCirc G advice (fun x => Law.pure (g x)) (9 * s + 2 * len Y) := by
  classical
  obtain ⟨F, hF, e⟩ := exists_circuit_on_bools h
  exact hasQCirc_iff.2 ⟨_, (hasQCircuit_pure hG hF).mono (by rw [card_idx]), fun x => by rw [Law.map_pure, e]⟩

theorem hasQCirc_id : HasQCirc G advice (Law.pure : X → Law X) s := by
  classical exact hasQCirc_iff.2 ⟨_, hasQCircuit_id, fun x => (Law.map_pure _ _).symm⟩

/-- Fair coins. -/
theorem hasQCirc_coins (hG : toffoliHadamard ⊆ G) (r : ℕ) : HasQCirc G advice (fun _ : X => unif (Str r)) (2 * r) := by
  classical
  have left : ∀ c : F2, (if decide (c = 1) then 1 else 0) = c := by decide
  have right : ∀ b : Bool, decide ((if b then 1 else 0 : F2) = 1) = b := by decide
  let e : Str r ≃ (Idx (Str r) → Bool) :=
    ⟨toBools, fun v i => if v ⟨i, ()⟩ then 1 else 0, fun x => funext fun i => left (x i), fun v => funext fun i => right (v i)⟩
  exact hasQCirc_iff.2 ⟨_, (hasQCircuit_coins (κ := Idx (Str r)) hG).mono (by rw [card_idx]; simp),
    fun _ => (law_bijective e.bijective).symm⟩

namespace HasQCirc

theorem mono (h : HasQCirc G advice f s) (le : s ≤ t) : HasQCirc G advice f t := by
  classical exact hasQCirc_iff.2 ((hasQCirc_iff.1 h).imp fun _ hg => ⟨hg.1.mono le, hg.2⟩)

protected theorem congr {g : X → Law Y} (h : HasQCirc G advice f s) (e : ∀ x, g x = f x) : HasQCirc G advice g s := by
  rwa [funext e]

theorem of_subset (h : HasQCirc G advice f s) (sub : G ⊆ G') : HasQCirc G' advice f s := by
  classical exact hasQCirc_iff.2 ((hasQCirc_iff.1 h).imp fun _ hg => ⟨hg.1.of_subset sub, hg.2⟩)

theorem of_classical (h : HasQCirc G .classical f s) : HasQCirc G advice f s := by
  classical exact hasQCirc_iff.2 ((hasQCirc_iff.1 h).imp fun _ hg => ⟨hg.1.of_classical, hg.2⟩)

/-- Output bits can be dropped or reordered at no cost. -/
theorem select (h : HasQCirc G advice f s) (p : Y → Z) (sel : Idx Z → Idx Y) (inj : sel.Injective)
    (hp : ∀ y i, bit i (p y) = bit (sel i) y) : HasQCirc G advice (fun x => (f x).map p) s := by
  classical
  obtain ⟨F, hF, e⟩ := hasQCirc_iff.1 h
  refine hasQCirc_iff.2 ⟨_, hF.select ⟨sel, inj⟩, fun x => ?_⟩
  simp only [e, Law.map_map]
  exact Law.map_congr _ fun y => funext fun i => congrArg (fun c : F2 => decide (c = 1)) (hp y i).symm

/-- Input bits that the attacker ignores cost nothing. -/
theorem restrict (h : HasQCirc G advice f s) (p : Z → X) (sel : Idx X → Idx Z) (inj : sel.Injective)
    (hp : ∀ z i, bit i (p z) = bit (sel i) z) : HasQCirc G advice (fun z => f (p z)) s := by
  classical
  obtain ⟨F, hF, e⟩ := hasQCirc_iff.1 h
  exact hasQCirc_iff.2 ⟨_, hF.restrict ⟨sel, inj⟩, fun z =>
    (congrArg F (funext fun i => congrArg (fun c : F2 => decide (c = 1)) (hp z i).symm)).trans (e (p z))⟩

protected theorem fst {f : X → Law (Y × Z)} (h : HasQCirc G advice f s) : HasQCirc G advice (fun x => (f x).map Prod.fst) s :=
  h.select _ Sum.inl Sum.inl_injective fun _ _ => rfl

protected theorem snd {f : X → Law (Y × Z)} (h : HasQCirc G advice f s) : HasQCirc G advice (fun x => (f x).map Prod.snd) s :=
  h.select _ Sum.inr Sum.inr_injective fun _ _ => rfl

variable (hG : toffoliHadamard ⊆ G)
include hG

/-- Run one attacker, run a second on some of its output bits, and return both outputs. -/
theorem extend {g : Z → Law W} (hf : HasQCirc G advice f s) (hg : HasQCirc G advice g t) (p : Y → Z) (sel : Idx Z → Idx Y)
    (hp : ∀ y i, bit i (p y) = bit (sel i) y) :
    HasQCirc G advice (fun x => (f x).bind fun y => (g (p y)).map (Prod.mk y)) (s + t + 2 * len Z) := by
  classical
  obtain ⟨F, hF, eF⟩ := hasQCirc_iff.1 hf
  obtain ⟨H, hH, eH⟩ := hasQCirc_iff.1 hg
  have read (y : Y) : toBools y ∘ sel = toBools (p y) := funext fun i => congrArg (fun c : F2 => decide (c = 1)) (hp y i).symm
  have same (x : X) : ((F (toBools x)).bind fun m => (H (m ∘ sel)).map (Sum.elim m)) =
      ((f x).bind fun y => (g (p y)).map (Prod.mk y)).map fun q => Sum.elim (toBools q.1) (toBools q.2) := by
    simp [eF, read, eH]
  exact hasQCirc_iff.2 ⟨_, (hF.extend hG hH sel).mono (by rw [card_idx]),
    fun x => (same x).trans (Law.map_congr _ fun q => by ext (_ | _) <;> rfl)⟩

protected theorem bind {g : Y → Law Z} (hf : HasQCirc G advice f s) (hg : HasQCirc G advice g t) :
    HasQCirc G advice (fun x => (f x).bind g) (s + t + 2 * len Y) :=
  (hf.extend hG hg (fun y => y) (fun i => i) fun _ _ => rfl).snd.congr fun x => by simp

/-- The input can be kept beside the output. -/
theorem withInput (hf : HasQCirc G advice f s) : HasQCirc G advice (fun x => (f x).map (Prod.mk x)) (s + 2 * len X) :=
  (((hasQCirc_id (s := 0)).extend hG hf (fun y => y) (fun i => i) fun _ _ => rfl).mono (by omega)).congr fun x => by simp

/-- The second attacker also sees the input of the first. -/
theorem bind_withInput {g : X × Y → Law Z} (hf : HasQCirc G advice f s) (hg : HasQCirc G advice g t) :
    HasQCirc G advice (fun x => (f x).bind fun y => g (x, y)) (s + t + 4 * len X + 2 * len Y) :=
  (((hf.withInput hG).bind hG hg).mono (by rw [len_prod]; omega)).congr fun x => by simp

/-- A Boolean circuit after the attacker. -/
protected theorem map {g : Y → Z} (hf : HasQCirc G advice f s) (hg : HasCirc g t) :
    HasQCirc G advice (fun x => (f x).map g) (s + 9 * t + 2 * len Y + 2 * len Z) :=
  (hf.bind hG (hg.hasQCirc hG)).mono (by omega)

/-- A Boolean circuit before the attacker. -/
protected theorem comp {g : Z → X} (hf : HasQCirc G advice f s) (hg : HasCirc g t) :
    HasQCirc G advice (fun z => f (g z)) (s + 9 * t + 4 * len X) :=
  (((hg.hasQCirc hG).bind hG hf).mono (by omega)).congr fun z => by simp

/-- Two independent runs on the same input. -/
protected theorem prod {g : X → Law Z} (hf : HasQCirc G advice f s) (hg : HasQCirc G advice g t) :
    HasQCirc G advice (fun x => (f x).prod (g x)) (s + t + 4 * len X) :=
  ((((hf.withInput hG).extend hG hg Prod.fst Sum.inl fun _ _ => rfl).select (fun q => (q.1.2, q.2)) (Sum.map Sum.inr id)
    (Sum.inr_injective.sumMap injective_id) (by rintro q (_ | _) <;> rfl)).mono (by omega)).congr
    fun x => by simp [Law.prod]

/-- Independent runs on separate inputs. -/
theorem piMap {ι : Type} [Fintype ι] [Nonempty Y] {f : ι → X → Law Y} (h : ∀ i, HasQCirc G advice (f i) s) :
    HasQCirc G advice (fun x : ι → X => Law.pi fun i => f i (x i)) (Fintype.card ι * (s + 4 * len X + 2 * len Y)) := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  suffices all : ∀ T : Finset ι, HasQCirc G advice
      (fun x : ι → X => (Law.pi fun i => if i ∈ T then f i (x i) else Law.pure y₀).map (Prod.mk x))
      (2 * len ((ι → X) × (ι → Y)) + T.card * (s + 2 * len X)) from
    ((all univ).snd.mono (le_of_eq (by simp only [len_prod, len_fun, card_univ]; ring))).congr fun x => by simp
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact (((IsProj.hasCirc (s := 0) (IsProj.id.prodMk (IsProj.const fun _ : ι => y₀))).hasQCirc hG).mono (by omega)).congr
      fun x => by simp
  | insert i T hi ih =>
    let sel : Idx (ι → X) ⊕ (Σ _ : ι, Idx Y) → (Idx (ι → X) ⊕ (Σ _ : ι, Idx Y)) ⊕ Idx Y :=
      Sum.elim (fun k => .inl (.inl k)) fun k => if k.1 = i then .inr k.2 else .inl (.inr k)
    have inj : sel.Injective := LeftInverse.injective (g := Sum.elim id fun k => .inr ⟨i, k⟩) <| by
      rintro (k | ⟨j, k⟩)
      · rfl
      · by_cases e : j = i <;> simp [sel, e]
    refine (((ih.extend hG (h i) (fun q => q.1 i) (fun k => .inl ⟨i, k⟩) fun _ _ => rfl).select
      (fun q => (q.1.1, update q.1.2 i q.2)) sel inj ?_).mono (le_of_eq (by rw [card_insert_of_notMem hi]; ring))).congr
      fun x => ?_
    · rintro q (k | ⟨j, k⟩)
      · rfl
      · by_cases e : j = i
        · rw [show sel (.inr ⟨j, k⟩) = .inr k from ite_eq_left e, e]
          exact congrArg (bit k) (update_self i q.2 q.1.2)
        · rw [show sel (.inr ⟨j, k⟩) = .inl (.inr ⟨j, k⟩) from ite_eq_right e]
          exact congrArg (bit k) (update_of_ne e ..)
    · have laws : (fun j => if j ∈ insert i T then f j (x j) else Law.pure y₀) =
          update (fun j => if j ∈ T then f j (x j) else Law.pure y₀) i (f i (x i)) :=
        funext fun j => by by_cases e : j = i <;> simp [update_apply, e]
      rw [laws, Law.pi_update]
      simp

/-- Independent runs on the same input. -/
protected theorem pi {ι : Type} [Fintype ι] [Nonempty Y] {f : ι → X → Law Y} (h : ∀ i, HasQCirc G advice (f i) s) :
    HasQCirc G advice (fun x => Law.pi fun i => f i x) (Fintype.card ι * (s + 8 * len X + 2 * len Y)) :=
  ((piMap hG h).comp hG (IsProj.hasCirc (s := 0) (IsProj.pi fun _ : ι => IsProj.id))).mono
    (le_of_eq (by rw [len_fun]; ring))

end HasQCirc

/-- A Boolean circuit with coins is a quantum circuit. -/
theorem _root_.Cryptography.HasRandomCirc.hasQCirc (hG : toffoliHadamard ⊆ G) (h : HasRandomCirc f s) :
    HasQCirc G advice f (13 * s + 4 * len X + 2 * len Y) := by
  obtain ⟨r, hr, g, hg, e⟩ := h
  have length : len (Str r) = r := by simp
  exact (((hasQCirc_coins hG r).bind_withInput hG (hg.hasQCirc hG)).mono (by omega)).congr e

end Shared.Quantum
