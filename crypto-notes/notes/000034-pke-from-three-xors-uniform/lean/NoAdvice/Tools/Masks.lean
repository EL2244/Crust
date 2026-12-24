import NoAdvice.Tools.Notions
import NoAdvice.Method.Constructor

/-! # Pseudorandom masks

The tools hide their tables under masks that look uniform on subspaces. These are the hybrid arguments about such masks
that all the tools share. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

variable {α : Type} {e : α → Unif.Tree}

/-- The advantage 1 is no condition. -/
theorem indist_one {β : Type} [Bits β] {μ ν : Law β} {s : ℕ} : μ ≈[s, 1] ν := fun _ _ => close_one μ ν _

@[ptime] theorem ptime_zeroOn {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
    {D : ∀ a, Finset (X a)} {x : ∀ a, X a → F2} (hD : PTime e D) (hx : PTime e x) :
    PTime e fun a => zeroOn (D a) (x a) :=
  have := hx.listed
  PTime.congr (f := fun a c => if c ∈ D a then 0 else x a c) (by ptime) fun a => funext fun c => by
    by_cases h : c ∈ D a <;> simp [zeroOn, h]

/-- Gives a name to a computed map, so that `ptime` does not look inside it. -/
theorem exists_name {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} (h : PTime e f) : ∃ g, PTime e g ∧ g = f :=
  ⟨f, h, rfl⟩

theorem listed_sum_right {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]
    (h : Unif.Listed e fun a => ι a ⊕ κ a) : Unif.Listed e κ :=
  .of_list (l := fun a => (allOf (ι a ⊕ κ a)).filterMap Sum.getRight?) (PTime.filterMap h PTime.var.getRight?)
    fun _ j => List.mem_filterMap.2 ⟨.inr j, by simp, rfl⟩

theorem uSpan_sumElim {M ι κ : α → Type} [∀ a, Coded (M a)] [∀ a, AddCommGroup (M a)] [∀ a, Module F2 (M a)]
    [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {U : ∀ a, ι a → Submodule F2 (M a)} {U' : ∀ a, κ a → Submodule F2 (M a)}
    (h : USpan (ext e ι) fun p => U p.1 p.2) (h' : USpan (ext e κ) fun p => U' p.1 p.2) :
    USpan (ext e fun a => ι a ⊕ κ a) fun p => Sum.elim (U p.1) (U' p.1) p.2 := by
  obtain ⟨l, hl, eq⟩ := h
  obtain ⟨l', hl', eq'⟩ := h'
  exact ⟨fun p => p.2.elim (fun i => l ⟨p.1, i⟩) fun j => l' ⟨p.1, j⟩, by ptime,
    fun | ⟨a, .inl i⟩ => eq ⟨a, i⟩ | ⟨a, .inr j⟩ => eq' ⟨a, j⟩⟩

variable [HasInput α]

/-- A string that looks uniform on a subspace hides a computed element of the subspace. -/
theorem Secure.add_mem {M : α → Type} [∀ a, Coded (M a)] [∀ a, AddCommGroup (M a)] [∀ a, Module F2 (M a)]
    [∀ a, Finite (M a)] {U : ∀ a, Submodule F2 (M a)} {μ : ∀ a, Law (M a)} (h : Secure e μ fun a => unifOn (U a))
    (v : ∀ a, M a) (mem : ∀ a, v a ∈ U a) (hv : PTime (ext e M) fun p => p.2 + v p.1 := by ptime) :
    Secure e (fun a => (μ a).map (· + v a)) fun a => unifOn (U a) :=
  (h.map (fun a x => x + v a) hv).congr (fun _ => rfl) fun a => (unifOn_map_add (mem a)).symm

/-- The second string is replaced for fixed coins of the first, and then the first is replaced. -/
theorem Secure.then_pair {β γ Ξ Ξ' Ω Ω' : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (Ξ a)]
    [∀ a, Coded (Ω' a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)] [∀ a, Finite (Ξ' a)] [∀ a, Nonempty (Ξ' a)]
    [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)]
    (f : ∀ a, Ξ a → β a) (f' : ∀ a, Ξ' a → β a) (g : ∀ a, Ξ a → Ω a → γ a) (g' : ∀ a, Ω' a → γ a)
    (first : Secure e (fun a => law (f a)) fun a => law (f' a))
    (second : Secure (ext e Ξ) (fun p => law (g p.1 p.2)) fun p => law (g' p.1))
    (hΞ : Coins e Ξ := by ptime) (hΩ' : Coins e Ω' := by ptime) (hf : PTime (ext e Ξ) fun p => f p.1 p.2 := by ptime)
    (hg' : PTime (ext e Ω') fun p => g' p.1 p.2 := by ptime) :
    Secure e (fun a => law fun p : Ξ a × Ω a => (f a p.1, g a p.1 p.2))
      fun a => law fun p : Ξ' a × Ω' a => (f' a p.1, g' a p.2) :=
  Secure.trans (ν := fun a => law fun p : Ξ a × Ω' a => (f a p.1, g' a p.2))
    (.law_prod (second.map (fun p y => (f p.1 p.2, y)) (hf.weaken.pair .var)) hΞ)
    (.law_prod' (first.weaken.map (fun p x => (x, g' p.1 p.2)) (PTime.var.pair hg'.weaken)) hΩ')

/-- `Secure.pi`, with the index as a part of the parameter. -/
theorem Secure.family {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {K K' M : (Σ a, ι a) → Type}
    [∀ i, Coded (K i)] [∀ i, Finite (K i)] [∀ i, Nonempty (K i)] [∀ i, Coded (K' i)] [∀ i, Finite (K' i)]
    [∀ i, Nonempty (K' i)] [∀ i, Coded (M i)] {f : ∀ i, K i → M i} {g : ∀ i, K' i → M i}
    (h : Secure (ext e ι) (fun i => law (f i)) fun i => law (g i)) (hι : Unif.Listed e ι := by ptime)
    (hK : Coins (ext e ι) K := by ptime) (hK' : Coins (ext e ι) K' := by ptime)
    (hf : PTime (ext (ext e ι) K) fun k => f k.1 k.2 := by ptime)
    (hg : PTime (ext (ext e ι) K') fun k => g k.1 k.2 := by ptime) :
    Secure e (fun a => law fun (k : ∀ i, K ⟨a, i⟩) i => f ⟨a, i⟩ (k i))
      fun a => law fun (k : ∀ i, K' ⟨a, i⟩) i => g ⟨a, i⟩ (k i) :=
  Secure.pi (fun a i => f ⟨a, i⟩) (fun a i => g ⟨a, i⟩) h hι hK hK' hf hg

section Tables
variable {X I J K K' : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (I a)]
  [∀ a, Finite (I a)] [∀ a, Coded (J a)] [∀ a, Finite (J a)] [∀ a, Finite (K a)] [∀ a, Nonempty (K a)]
  [∀ a, Finite (K' a)] [∀ a, Nonempty (K' a)]

/-- Two families of tables look uniform on their windows if the first does, and the second does for fixed coins of the
first. -/
theorem secure_sumElim [∀ a, Coded (K a)] (win : ∀ a, I a ⊕ J a → Finset (X a)) (f : ∀ a, K a → I a → Table (X a))
    (g : ∀ a, K a → K' a → J a → Table (X a))
    (first : Secure e (fun a => law (f a)) fun a => unifIn fun i => Bl (win a (.inl i)))
    (second : Secure (ext e K) (fun p => law (g p.1 p.2)) fun p => unifIn fun j => Bl (win p.1 (.inr j)))
    (hZ : Unif.Listed e fun a => X a → F2) (hJ : Unif.Listed e J) (hwin : PTime e win) (hK : Coins e K)
    (hf : PTime (ext e K) fun p => f p.1 p.2) :
    Secure e (fun a => law fun p : K a × K' a => Sum.elim (f a p.1) (g a p.1 p.2))
      fun a => unifIn fun i => Bl (win a i) := by
  have := hwin.listed
  refine ((Secure.then_pair f (fun a (u : ∀ i, Bl (win a (.inl i))) i => (u i : Table (X a))) g
    (fun a (u : ∀ j, Bl (win a (.inr j))) j => (u j : Table (X a))) first second hK (by ptime) hf).map
    fun _ p => Sum.elim p.1 p.2).congr (fun _ => rfl) fun a => ?_
  rw [unifIn, ← law_equiv (Equiv.sumPiEquivProdPi fun o => Bl (win a o)).symm]
  exact law_congr fun p => funext fun o => by cases o <;> rfl

end Tables

/-- Every string is a function of its own key that looks uniform on a subspace, and the function is determined by the
keys of smaller rank. Then the strings look uniform together. -/
theorem secure_in_order {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {K M : ∀ a, ι a → Type}
    [∀ a i, Coded (K a i)] [∀ a i, Finite (K a i)] [∀ a i, Nonempty (K a i)] [∀ a i, Coded (M a i)]
    {U : ∀ a i, Type} [∀ a i, Coded (U a i)] [∀ a i, Finite (U a i)] [∀ a i, Nonempty (U a i)]
    (rk : ∀ a, ι a → ℕ) (F : ∀ a, (∀ i, K a i) → ∀ i, K a i → M a i) (Y : ∀ a i, U a i → M a i)
    (dep : ∀ a i k k', (∀ j, rk a j < rk a i → k j = k' j) → F a k i = F a k' i)
    (h : Secure (ext (ext e ι) fun p => ∀ i, K p.1 i) (fun q => law (F q.1.1 q.2 q.1.2)) fun q => law (Y q.1.1 q.1.2))
    (hι : Unif.Listed e ι) (hrk : PTime (ext e ι) fun p => rk p.1 p.2) (hK : Coins (ext e ι) fun p => K p.1 p.2)
    (hU : Coins (ext e ι) fun p => U p.1 p.2)
    (hF : PTime (ext (ext e fun a => ∀ i, K a i) fun p => ι p.1) fun q => F q.1.1 q.1.2 q.2 (q.1.2 q.2))
    (hY : PTime (ext (ext e ι) fun p => U p.1 p.2) fun q => Y q.1.1 q.1.2 q.2) :
    Secure e (fun a => law fun (k : ∀ i, K a i) i => F a k i (k i))
      fun a => law fun (u : ∀ i, U a i) i => Y a i (u i) := by
  classical
  refine Secure.triangular rk (fun a k i => F a k i (k i)) Y (fun a i k k' own h => by rw [own, dep a i k k' h])
    (h.congr (fun q => law_congr fun c => ?_) fun _ => rfl) hι (by ptime) hK hU hF hY
  rw [Function.update_self, dep _ _ _ q.2 fun j lt => Function.update_of_ne (by rintro rfl; exact lt.false) ..]

end NoAdvice
