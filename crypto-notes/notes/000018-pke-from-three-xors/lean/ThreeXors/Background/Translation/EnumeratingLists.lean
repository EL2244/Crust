import ThreeXors.Background.Translation.SumsProgramsAndCircuits
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters
import Foundations.Prob.Pairwise

/-! # Lists of outcomes and uniform distributions

The working statement of the general construction (Theorem 29.11) takes sums and probabilities over lists. If a list has
one entry f(ω) for each ω (`Enum`), then it stands for the random variable f. So indistinguishability and
pseudorandomness mean the same there as in the library (`ind_iff`, `pseudorandom_iff`). The formal proof of the main
theorem does not pass through this file. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open ThreeXors.Bridge ThreeXors.Split Pke.WeakPrfs.Lin

variable {α β Ω Ω' : Type}

/-- The list consists of the values of f, one for each argument. -/
def Enum (l : List α) (f : Ω → α) : Prop := ∃ l₀, ThreeXors.Full l₀ ∧ l₀.map f = l

/-- A full list stands for a uniform element. -/
theorem enum_full {l : List α} (h : ThreeXors.Full l) : Enum l fun a => a := ⟨l, h, List.map_id' l⟩
theorem enum_finRange (n : ℕ) : Enum (List.finRange n) fun a => a :=
  enum_full ⟨List.nodup_finRange _, List.mem_finRange⟩
theorem enum_bits (n : ℕ) : Enum (ThreeXors.bits n) fun a : V n => a := enum_full (ThreeXors.full_bits n)

/-- The list of pairs stands for two independent variables. -/
theorem Enum.pairs {l : List α} {k : List β} {f : Ω → α} {g : Ω' → β} (h : Enum l f) (h' : Enum k g) :
    Enum (ThreeXors.pairs l k) fun p : Ω × Ω' => (f p.1, g p.2) := by
  obtain ⟨l₀, a, rfl⟩ := h
  obtain ⟨k₀, b, rfl⟩ := h'
  refine ⟨_, a.pairs b, ?_⟩
  simp only [ThreeXors.pairs, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

theorem Enum.mem {l : List α} {f : Ω → α} (h : Enum l f) {a : α} : a ∈ l ↔ ∃ ω, f ω = a := by
  obtain ⟨l₀, h, rfl⟩ := h
  simp only [List.mem_map, h.2, true_and]

/-- If a set can be listed at all, then `Generic.all` lists it without repetition. -/
theorem all_spec {P : α → Prop} (h : ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ P a) :
    (Generic.all P).Nodup ∧ ∀ a, a ∈ Generic.all P ↔ P a := by
  unfold Generic.all
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The list of a finite set stands for any injective parametrization of that set. -/
theorem enum_all [Finite Ω] {P : α → Prop} {f : Ω → α} (inj : Function.Injective f) (h : ∀ a, P a ↔ ∃ ω, f ω = a) :
    Enum (Generic.all P) f := by
  have := Fintype.ofFinite Ω
  -- The values of f list the set, so `Generic.all` does as well.
  obtain ⟨nd, mem⟩ := all_spec (P := P) ⟨Finset.univ.toList.map f,
    List.pairwise_map.2 ((Finset.nodup_toList _).imp fun n e => n (inj e)), fun a => by
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, h]⟩
  generalize Generic.all P = l at nd mem
  -- Take a preimage of each entry.
  have ex : ∀ l : List α, (∀ a ∈ l, ∃ ω, f ω = a) → ∃ l₀ : List Ω, l₀.map f = l := fun l => by
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons a l ih =>
      intro hl
      obtain ⟨ω, rfl⟩ := hl a List.mem_cons_self
      obtain ⟨l₀, rfl⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      exact ⟨ω :: l₀, rfl⟩
  obtain ⟨l₀, rfl⟩ := ex l fun a ha => (h a).1 ((mem a).1 ha)
  -- By injectivity, these preimages are all of Ω, each once.
  refine ⟨l₀, ⟨(List.pairwise_map.1 nd).imp fun n e => n (congrArg f e), fun ω => ?_⟩, rfl⟩
  obtain ⟨ω', m, e⟩ := List.mem_map.1 ((mem _).2 ((h _).2 ⟨ω, rfl⟩))
  exact inj e ▸ m

/-- The list of a whole finite type stands for a uniform element. -/
theorem enum_all_true [Finite α] : Enum (Generic.all fun _ : α => True) fun a => a :=
  enum_all (fun _ _ e => e) fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => trivial⟩

/-- A sum over the list is a sum over the coins. -/
theorem Enum.sum [Fintype Ω] {l : List α} {f : Ω → α} (h : Enum l f) (g : α → F2) :
    @Eq F2 (List.sum (α := Fin 2) (l.map g)) (∑ ω, g (f ω)) := by
  classical
  obtain ⟨l₀, h, rfl⟩ := h
  refine Eq.trans (congrArg (List.sum (α := Fin 2)) List.map_map) ?_
  refine Eq.trans (List.sum_toFinset (fun ω => g (f ω)) h.1).symm (Finset.sum_congr ?_ fun _ _ => rfl)
  exact Finset.ext fun x => ⟨fun _ => Finset.mem_univ x, fun _ => List.mem_toFinset.2 (h.2 x)⟩

/-- The list of a finite set is as long as the set is large. -/
theorem length_all [Fintype α] [DecidableEq α] (G : Finset α) : (Generic.all (· ∈ G)).length = G.card := by
  obtain ⟨nd, mem⟩ := all_spec (P := (· ∈ G)) ⟨G.toList, Finset.nodup_toList _, fun _ => Finset.mem_toList⟩
  rw [← List.toFinset_card_of_nodup nd]
  exact congrArg Finset.card (Finset.ext fun a => List.mem_toFinset.trans (mem a))

/-- A fraction of the list is a probability over uniform coins. -/
theorem Enum.prob [Finite Ω] [Nonempty Ω] {l : List α} {f : Ω → α} (h : Enum l f) (E : α → Prop) :
    ((ThreeXors.prob l E : ℚ) : ℝ) = (unif Ω).pr fun ω => E (f ω) := by
  have := Fintype.ofFinite Ω
  obtain ⟨l₀, h, rfl⟩ := h
  rw [prob_map, ← ThreeXors.Bridge.prob_eq h, Pke.prob_eq]

/-- The two ways of writing the advantage 2^(−L) at level L agree. -/
theorem inv_cast (L : ℕ) : ((Generic.inv L : ℚ) : ℝ) = lv L := by
  unfold Generic.inv lv
  push_cast
  rfl

/-- Indistinguishability over lists of outcomes is indistinguishability of the variables that they stand for. -/
theorem ind_iff [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {ι : Type} [Finite ι] {l : List α} {l' : List β}
    {f : Ω → α} {g : Ω' → β} (h : Enum l f) (h' : Enum l' g) (X : α → ι → F2) (Y : β → ι → F2) (s : ℕ) (ε : ℚ) :
    Generic.Ind (ι := ι) l X l' Y s ε ↔ (law fun ω => X (f ω)) ≈[s, ε] law fun ω => Y (g ω) := by
  -- A fixed distinguisher has the same advantage in both senses.
  have key (D : (ι → F2) → F2) :
      (let d := ThreeXors.prob l (fun ω => @Eq (Fin 2) (D (X ω)) 1) - ThreeXors.prob l' fun ω => @Eq (Fin 2) (D (Y ω)) 1
      d ≤ ε ∧ -d ≤ ε) ↔
          |((law fun ω => X (f ω)).pr fun a => D a = 1) - (law fun ω => Y (g ω)).pr fun a => D a = 1| ≤ ε := by
    rw [pr_law, pr_law, ← h.prob fun a => D (X a) = 1, ← h'.prob fun a => D (Y a) = 1, ← Rat.cast_sub, ← Rat.cast_abs,
      Rat.cast_le, abs_le']
    rfl
  exact ⟨fun H D hD => (key D).1 (H (fun z _ => D z) (hasCircuit (hasCircuit_unit_iff.2 hD))),
    fun H A hA => (key fun z => A z ()).2 (H _ (hasCircuit_unit_iff.1 (hasCircuit_iff.2 (circ_iff.1 hA))))⟩

/-- Pseudorandomness means the same in the working definitions and in the library. -/
theorem pseudorandom_iff {r : ℕ} {ι : Type} [Finite ι] (X : Fin (r + 1) → ι → F2) (s : ℕ) (ε : ℚ) :
    Generic.Pseudorandom (ι := ι) X s ε ↔ Pseudorandom s ε X :=
  ind_iff (enum_finRange _) (enum_all_true (α := ι → F2)) X id s ε

/-- Every finite nonempty set is numbered from 0 to some r. -/
theorem exists_fin_equiv (Ω : Type) [Finite Ω] [Nonempty Ω] : ∃ r, Nonempty (Fin (r + 1) ≃ Ω) := by
  have := Fintype.ofFinite Ω
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card Ω = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  exact ⟨r, ⟨(hr ▸ Fintype.equivFin Ω).symm⟩⟩

end Pke.GeneralProof
