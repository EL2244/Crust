import OneWayToHiding.Line.Families

/-! # A position in superposition

The state of a walk lies in a register of `j` qubits, which holds a code for the position and for two more qubits, beside the
shared qubits `G`. A task is to change that state, on a set of positions, in a given way. Any code can be turned into any other
cheaply. So the circuit may use one in which some of the qubits name the piece of the line that the position is in, and let
these select the program. -/

noncomputable section
namespace OneWayToHiding.Line
open Shared.Quantum Function
variable {a b h j k m m' s s' : ℕ} {G F : Type}

/-- The part of the state at one position. -/
abbrev Site (G : Type) : Type := Bool × Bool → Ket (G → Bool)

abbrev Evolution (a b : ℕ) (G : Type) : Type := Oracles a b → (ℤ → Site G) → ℤ → Site G

abbrev Code (F : Type) : Type := ℤ → Bool × Bool → F → Bool

def Separates (code : Code F) (A : Set ℤ) : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ v w, code x v = code y w → x = y ∧ v = w

/-- The state `Ψ` of the qubits holds the parts of `Φ` at the positions `A`. -/
def Holds (code : Code F) (A : Set ℤ) (Ψ : Ket (G ⊕ F → Bool)) (Φ : ℤ → Site G) : Prop := ∀ x ∈ A, ∀ w, slice Ψ (code x w) = Φ x w

def Performs (code : Code F) (A : Set ℤ) (U : Action a b (G ⊕ F)) (M : Evolution a b G) : Prop :=
  ∀ o Ψ Φ, Holds code A Ψ Φ → Holds code A (U o Ψ) (M o Φ)

/-- A collection of tasks: to carry out `M` on the positions `A`. -/
abbrev Tasks (a b : ℕ) (G : Type) : Type := (A : Set ℤ) → (M : Evolution a b G) → Prop

/-- One cheap family performs all the tasks, with any code of `j` qubits. -/
def Handles (h j : ℕ) (tasks : Tasks a b G) (m s : ℕ) : Prop :=
  ∀ (F : Type) [Fintype F], Fintype.card F = j → ∃ 𝓕 : Set (Action a b (G ⊕ F)), Cheap h 𝓕 m s ∧
    ∀ A M, tasks A M → ∀ code, Separates code A → ∃ U ∈ 𝓕, Performs code A U M

/-- The positions `A` lie among `N` consecutive ones. -/
def Short (N : ℕ) (A : Set ℤ) : Prop := ∀ x ∈ A, ∀ y ∈ A, x - y < N

/-- The residue modulo 2^c takes `c` bits, and tells apart numbers that are closer than 2^c. -/
theorem exists_digits (c : ℕ) : ∃ digits : ℤ → Bits c,
    ∀ x y : ℤ, x - y < (2 ^ c : ℕ) → y - x < (2 ^ c : ℕ) → digits x = digits y → x = y := by
  have e : ZMod (2 ^ c) ≃ Bits c := Fintype.equivOfCardEq (by simp)
  refine ⟨fun x => e x, fun x y lo hi same => sub_eq_zero.1 ?_⟩
  exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (e.injective same.symm)) (abs_sub_lt_iff.2 ⟨lo, hi⟩)

/-- There is a code of `c + 2` qubits for 2^c positions, and one of its qubits is the flag. -/
theorem exists_code (c : ℕ) : ∃ code : Code (Fin c ⊕ Bool), (∀ N ≤ 2 ^ c, ∀ A, Short N A → Separates code A) ∧
    (∀ x w, code x w (.inr true) = w.2) ∧ code 0 (true, false) = fun _ => false := by
  obtain ⟨digits, apart⟩ := exists_digits c
  refine ⟨fun x w => Sum.elim (fun i => xor (digits 0 i) (digits x i)) fun i => bif i then w.2 else !w.1,
    fun N le A short x hx y hy v w same => ⟨?_, ?_⟩, fun _ _ => rfl, by ext (_ | _ | _) <;> simp⟩
  · have le := Int.ofNat_le.2 le
    exact apart x y ((short x hx y hy).trans_le le) ((short y hy x hx).trans_le le)
      (funext fun i => by simpa using congrFun same (.inl i))
  · exact Prod.ext (by simpa using congrFun same (.inr false)) (congrFun same (.inr true))

variable [Finite G] {tasks tasks' tasks'' : Tasks a b G}

/-- It is enough to perform each task with one code of our choice. -/
theorem handles_of_code [Fintype F] {𝓕 : Set (Action a b (G ⊕ F))} (cheap : Cheap h 𝓕 m s) (card : Fintype.card F = j)
    (hk : 2 * j + 1 ≤ 2 ^ k) (hm : j + 2 + k ≤ m)
    (H : ∀ A M, tasks A M → ∃ code, Separates code A ∧ ∃ U ∈ 𝓕, Performs code A U M) : Handles h j tasks (m + 2) s := by
  intro F' _ card'
  have e : F ≃ F' := Fintype.equivOfCardEq (card.trans card'.symm)
  let recode (σ : Equiv.Perm (F' → Bool)) : Action a b (G ⊕ F') := placed Embedding.inr (permute σ)
  let rename (U : Action a b (G ⊕ F)) := placed (Equiv.sumCongr (Equiv.refl G) e).toEmbedding U
  have recodings : Cheap h (Set.range recode) m 0 :=
    ((cheap_permute (G := F') (k := k) (by omega)).mono subset_rfl (by omega) le_rfl).place
      (by rintro _ ⟨σ, rfl⟩; exact ⟨_, _, ⟨σ, rfl⟩, rfl⟩)
  have renamed : Cheap h (rename '' 𝓕) m s := cheap.place (by rintro _ ⟨U, hU, rfl⟩; exact ⟨_, U, hU, rfl⟩)
  refine ⟨_, ((recodings.andThen renamed).andThen (recodings.mono subset_rfl m.le_succ le_rfl)).mono subset_rfl le_rfl (by omega),
    fun A M task given apart => ?_⟩
  obtain ⟨ours, apart', U, hU, performs⟩ := H A M task
  have inj {code : Code F'} (apart : Separates code A) : Injective fun x : A × Bool × Bool => code x.1 x.2 := fun x y same =>
    have := apart _ x.1.2 _ y.1.2 _ _ same
    Prod.ext (Subtype.ext this.1) this.2
  have := Finite.of_injective _ (inj apart)
  obtain ⟨σ, moves⟩ := Equiv.Perm.exists_extending_pair _ _ (inj apart) <| inj (code := fun x w => ours x w ∘ e.symm)
    fun x hx y hy v w same => apart' x hx y hy v w (funext fun i => by simpa using congrFun same (e i))
  have recoded (σ o Ψ c) : slice (recode σ o Ψ) c = slice Ψ (σ c) := funext fun z => congrArg Ψ (overwrite_inr ..)
  refine ⟨_, ⟨_, ⟨_, ⟨σ.symm, rfl⟩, _, ⟨U, hU, rfl⟩, rfl⟩, _, ⟨σ, rfl⟩, rfl⟩, fun o Ψ Φ holds x hx w => ?_⟩
  have inner := performs o (fun v => recode σ.symm o Ψ (v ∘ (Equiv.sumCongr (Equiv.refl G) e).symm)) Φ (fun y hy v => by
    rw [← holds y hy, ← σ.symm_apply_apply (given y v), ← recoded σ.symm o, show σ (given y v) = _ from moves (⟨y, hy⟩, v)]
    exact funext fun z => congrArg (recode σ.symm o Ψ) (by ext (_ | _) <;> rfl)) x hx w
  refine ((recoded σ o ..).trans ?_).trans inner
  rw [show σ (given x w) = _ from moves (⟨x, hx⟩, w)]
  simp only [rename, placed_equiv]
  exact funext fun z => congrArg (U o _) (by ext (_ | i); exacts [rfl, congrArg (ours x w) (e.symm_apply_apply i)])

namespace Handles

omit [Finite G] in
theorem mono (H : Handles h j tasks m s) (sub : ∀ A M, tasks' A M → tasks A M) (hm : m ≤ m') (hs : s ≤ s') :
    Handles h j tasks' m' s' := fun F _ card =>
  let ⟨𝓕, cheap, performs⟩ := H F card
  ⟨𝓕, cheap.mono subset_rfl hm hs, fun A M task => performs A M (sub A M task)⟩

theorem andThen (H : Handles h j tasks m s) (H' : Handles h j tasks' m s')
    (sub : ∀ A M, tasks'' A M → ∃ M₁ M₂, tasks A M₁ ∧ tasks' A M₂ ∧ ∀ o, M o = M₂ o ∘ M₁ o) :
    Handles h j tasks'' (m + 1) (s + s') := fun F _ card => by
  obtain ⟨𝓕, cheap, performs⟩ := H F card
  obtain ⟨𝓕', cheap', performs'⟩ := H' F card
  refine ⟨_, cheap.andThen cheap', fun A M task code apart => ?_⟩
  obtain ⟨M₁, M₂, task₁, task₂, eq⟩ := sub A M task
  obtain ⟨U, hU, first⟩ := performs A M₁ task₁ code apart
  obtain ⟨V, hV, second⟩ := performs' A M₂ task₂ code apart
  exact ⟨_, ⟨U, hU, V, hV, rfl⟩, fun o Ψ Φ holds => eq o ▸ second o _ _ (first o Ψ Φ holds)⟩

omit [Finite G] in
theorem iterate (H : Handles h j tasks m s) (k : ℕ) (sub : ∀ A M, tasks' A M → ∃ M₁, tasks A M₁ ∧ ∀ o, M o = (M₁ o)^[k]) :
    Handles h j tasks' m (k * (s + overhead m)) := fun F _ card => by
  obtain ⟨𝓕, cheap, performs⟩ := H F card
  refine ⟨_, cheap.iterate k, fun A M task code apart => ?_⟩
  obtain ⟨M₁, task₁, eq⟩ := sub A M task
  obtain ⟨U, hU, once⟩ := performs A M₁ task₁ code apart
  have many (k : ℕ) : Performs code A (fun o => (U o)^[k]) fun o => (M₁ o)^[k] := by
    induction k with
    | zero => exact fun _ _ _ holds => holds
    | succ k ih => exact fun o Ψ Φ holds => ih o _ _ (once o Ψ Φ holds)
  exact ⟨_, ⟨U, hU, rfl⟩, fun o => eq o ▸ many k o⟩

/-- **Tasks on 2^c pieces of the line are done all at once,** at the cost of one. -/
theorem pieces {c : ℕ} (H : Handles h (j + 2) tasks m s) (short : ∀ A M, tasks A M → Short (2 ^ j) A)
    (hk : 2 * (j + c + 2) + 1 ≤ 2 ^ k) (hm : j + 4 + k ≤ m)
    (sub : ∀ A M, tasks' A M → ∃ index : ℤ → Bits c, ∀ i, ∃ M₁, tasks {x | x ∈ A ∧ index x = i} M₁ ∧
      ∀ o Φ, ∀ x ∈ A, index x = i → M o Φ x = M₁ o Φ x) : Handles h (j + c + 2) tasks' (m + c + 2) s := by
  obtain ⟨𝓕, cheap, performs⟩ := H (Fin j ⊕ Bool) (by simp)
  obtain ⟨code, apart, -⟩ := exists_code j
  let regroup : Action a b _ → _ := placed (Equiv.sumAssoc G (Fin j ⊕ Bool) (Fin c)).toEmbedding
  have all : Cheap h (regroup '' (selected '' {V | ∀ i, V i ∈ 𝓕})) (m + c) s :=
    ((cheap.select (Fin c)).mono subset_rfl (by simp) le_rfl).place (by rintro _ ⟨U, hU, rfl⟩; exact ⟨_, U, hU, rfl⟩)
  refine handles_of_code all (by simp; omega) hk (by omega) fun A M task => ?_
  obtain ⟨index, parts⟩ := sub A M task
  choose M₁ task₁ eq using parts
  replace apart (i) := apart _ le_rfl _ (short _ _ (task₁ i))
  choose V hV does using fun i => performs _ _ (task₁ i) code (apart i)
  refine ⟨fun x w => Sum.elim (code x w) (index x), fun x hx y hy v w same => ?_, _, ⟨_, ⟨V, hV, rfl⟩, rfl⟩,
    fun o Ψ Φ holds x hx w => ?_⟩
  · exact apart (index y) x ⟨hx, congrArg (· ∘ Sum.inr) same⟩ y ⟨hy, rfl⟩ v w (congrArg (· ∘ Sum.inl) same)
  · rw [eq _ o Φ x hx rfl]
    refine (slice_regroup ..).trans (does (index x) o
      (slice (fun v => Ψ (v ∘ (Equiv.sumAssoc G (Fin j ⊕ Bool) (Fin c)).symm)) (index x)) Φ (fun y hy v => ?_) x ⟨hx, rfl⟩ w)
    exact (slice_slice Ψ (code y v) (index x)).trans (hy.2 ▸ holds y hy.1 v)

end Handles
end OneWayToHiding.Line
