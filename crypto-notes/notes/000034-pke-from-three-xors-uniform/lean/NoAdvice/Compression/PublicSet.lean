import NoAdvice.Method.ContextFirst
import NoAdvice.Method.FastTime
import NoAdvice.PublicKeys.Reduction
import ThreeXors.Compression.NoiseSystem.CommonZerosOfSeed

/-! # Tables that look alike on a public set

A random seed selects a set of points. The adversary sees the seed, and the entries of a random table on that set. This
file has the rules for reductions between such games. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst NoAdvice.Fast
namespace NoAdvice
open Pke Pke.Keys Pke.BiasedNoise Unif

/-- The seed, the set, and the table with 0 outside the set. -/
def seenOn {X K : Type} (A : Atom X K) (μ : Law (Table X)) : Law (K × Table X × Table X) :=
  A.seed.bind fun k => μ.map fun T => (k, A.ind k, T * A.ind k)

/-! ## Overwriting a part of the seed -/

namespace Compression
open Function
variable {X I I' : Type} [Fintype X] [Fintype I] [Fintype I'] {U : I' → Keys.Sub X} {j : I → I'} (inj : Injective j)
include inj

/-- A uniform seed stays uniform if the tables at the places j are drawn again. -/
theorem law_extend_seed :
    (law fun p : Submodule.pi Set.univ U × Submodule.pi Set.univ fun i => U (j i) => extend j p.2.1 p.1.1) =
      unifOn (Submodule.pi Set.univ U) := by
  classical
  have mem (s : Submodule.pi Set.univ U) (y : Submodule.pi Set.univ fun i => U (j i)) :
      extend j y.1 s.1 ∈ Submodule.pi Set.univ U := fun i _ => by
    by_cases hit : ∃ k, j k = i
    · obtain ⟨k, rfl⟩ := hit
      exact inj.extend_apply y.1 s.1 k ▸ y.2 k trivial
    · exact extend_apply' y.1 s.1 i hit ▸ s.2 i trivial
  refine law_comp (law_of_surjective (.mk' (fun p : _ × _ => (⟨_, mem p.1 p.2⟩ : Submodule.pi Set.univ U))
    fun _ _ => Subtype.ext (Function.extend_add ..)) fun s => ?_) Subtype.val
  refine ⟨(s, ⟨fun i => s.1 (j i), fun _ _ => s.2 _ trivial⟩), Subtype.ext (funext fun i => ?_)⟩
  by_cases hit : ∃ k, j k = i
  · obtain ⟨k, rfl⟩ := hit
    exact inj.extend_apply ..
  · exact extend_apply' _ _ _ hit

omit [Fintype X] in
/-- A common zero of all the tables is a common zero of those at the places j. -/
theorem zeros_mul_extend (s : I' → Table X) (y : I → Table X) :
    zeros y * zeros (extend j y s) = zeros (extend j y s) := by
  funext x
  rcases F2.eq_zero_or_one (zeros y x) with out | one
  · obtain ⟨i, -, zero⟩ := Finset.prod_eq_zero_iff.1 ((zeros_apply ..).symm.trans out)
    rw [Pi.mul_apply, out, zero_mul, zeros_apply, Finset.prod_eq_zero (Finset.mem_univ (j i))]
    rwa [inj.extend_apply]
  · rw [Pi.mul_apply, one, one_mul]

/-- What is seen with the whole seed can be drawn from what is seen with a part of it. -/
theorem seenOn_extend (μ : Law (Table X)) : seenOn (seedAtom U) μ =
    (unif (Submodule.pi Set.univ U)).bind fun s => (seenOn (seedAtom fun i => U (j i)) μ).map fun v =>
      (extend j v.1 s.1, zeros (extend j v.1 s.1), v.2.2 * zeros (extend j v.1 s.1)) := by
  simp only [seenOn, seedAtom, Law.bind_map, Law.map_map, mul_assoc, zeros_mul_extend inj]
  exact congrArg (Law.bind · _) ((law_extend_seed inj).symm.trans (law_prod _))

end Compression

/-! ## The rules -/

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X K ι κ : α → Type} [∀ a, Fintype (X a)] [∀ a, Coded (X a)]
  [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

/-- No algorithm finds an i with the property c for which it tells the tables μ and ν apart on the public set. -/
def AlikeOn (e : α → Unif.Tree) (A : ∀ a, Atom (X a) (K a)) (c : ∀ a, ι a → Prop)
    (μ ν : ∀ a, ι a → Law (Table (X a))) : Prop :=
  Secure (sub (ext e ι) fun p => c p.1 p.2) (fun p => seenOn (A p.1.1) (μ p.1.1 p.1.2))
    fun p => seenOn (A p.1.1) (ν p.1.1 p.1.2)

namespace AlikeOn
variable {A : ∀ a, Atom (X a) (K a)} {c : ∀ a, ι a → Prop} {c' : ∀ a, κ a → Prop} {μ ν π : ∀ a, ι a → Law (Table (X a))}
  {μ' ν' : ∀ a, κ a → Law (Table (X a))}

theorem symm (h : AlikeOn e A c μ ν) : AlikeOn e A c ν μ := Secure.symm h

theorem trans (h : AlikeOn e A c μ ν) (h' : AlikeOn e A c ν π) : AlikeOn e A c μ π := Secure.trans h h'

/-- A special case, at a computed parameter. -/
theorem special (h : AlikeOn e A c μ ν) (φ : ∀ a, κ a → ι a)
    (eq : ∀ a k, c' a k → c a (φ a k) ∧ μ' a k = μ a (φ a k) ∧ ν' a k = ν a (φ a k))
    (hφ : PTime (ext e κ) fun p => φ p.1 p.2 := by ptime) : AlikeOn e A c' μ' ν' :=
  (Secure.pull h (fun p : {p : Σ a, κ a // c' p.1 p.2} => ⟨⟨p.1.1, φ p.1.1 p.1.2⟩, (eq _ _ p.2).1⟩)
    ((ptree_ext.node hφ).pull _ ptree_sub)).congr
    (fun p => congrArg _ (eq _ _ p.2).2.1) fun p => congrArg _ (eq _ _ p.2).2.2

/-- A step of a reduction: draw the coins Ξ, ask for a challenge at a computed parameter, and add a computed table. -/
theorem step (h : AlikeOn e A c μ ν) (points : Unif.Listed e fun a => X a → F2) (Ξ : α → Type) [∀ a, Coded (Ξ a)]
    [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)] (φ : ∀ a, κ a → Ξ a → ι a) (R : ∀ a, κ a → Ξ a → Table (X a))
    (ok : ∀ a k ξ, c' a k → c a (φ a k ξ))
    (left : ∀ a k, μ' a k = (unif (Ξ a)).bind fun ξ => (μ a (φ a k ξ)).map (R a k ξ + ·))
    (right : ∀ a k, ν' a k = (unif (Ξ a)).bind fun ξ => (ν a (φ a k ξ)).map (R a k ξ + ·))
    (hφ : PTime (ext e fun a => κ a × Ξ a) fun p => φ p.1 p.2.1 p.2.2 := by ptime)
    (hR : PTime (ext e fun a => κ a × Ξ a) fun p => R p.1 p.2.1 p.2.2 := by ptime) (hΞ : Coins e Ξ := by ptime) :
    AlikeOn e A c' μ' ν' := by
  have swap (a k) (μ : Ξ a → Law (Table (X a))) : seenOn (A a) ((unif (Ξ a)).bind fun ξ => (μ ξ).map (R a k ξ + ·)) =
      (unif (Ξ a)).bind fun ξ => (seenOn (A a) (μ ξ)).map fun v => (v.1, v.2.1, R a k ξ * v.2.1 + v.2.2) := by
    simp only [seenOn, Law.bind_map, Law.map_map, add_mul]
    exact Law.bind_comm ..
  exact Secure.reduction h (fun p => Ξ p.1.1) (fun p ξ => ⟨⟨p.1.1, φ p.1.1 p.1.2 ξ⟩, ok _ _ ξ p.2⟩)
    (fun p ξ v => (v.1, v.2.1, R p.1.1 p.1.2 ξ * v.2.1 + v.2.2)) (fun _ => (congrArg _ (left ..)).trans (swap ..))
    fun _ => (congrArg _ (right ..)).trans (swap ..)

/-- A hybrid argument along a set that grows by one element at a time. -/
theorem chain [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] (H : ∀ a, ι a → Finset (κ a) → Law (Table (X a)))
    (hκ : Unif.Listed e κ) (h : AlikeOn e A (fun a (p : ι a × κ a × Finset (κ a)) => c a p.1 ∧ p.2.1 ∉ p.2.2)
      (fun a p => H a p.1 (insert p.2.1 p.2.2)) fun a p => H a p.1 p.2.2) :
    AlikeOn e A c (fun a i => H a i .univ) fun a i => H a i ∅ :=
  Secure.chain_insert (ι := fun p => κ p.1.1) (fun _ _ => 0) (fun p U => seenOn (A p.1.1) (H p.1.1 p.1.2 U))
    (Secure.pull h fun q => ⟨⟨q.1.1.1.1, q.1.1.1.2, q.1.2⟩, q.1.1.2, q.2.1⟩)

/-- More tables in the seed only make the public set smaller. -/
theorem more_seeds {I I' : α → Type} [∀ a, Fintype (I a)] [∀ a, Coded (I a)] [∀ a, Fintype (I' a)] [∀ a, Coded (I' a)]
    {U : ∀ a, I' a → Keys.Sub (X a)} (j : ∀ a, I a → I' a)
    (h : AlikeOn e (fun a => seedAtom fun i => U a (j a i)) c μ ν) (inj : ∀ a, Function.Injective (j a))
    (points : Unif.Listed e fun a => X a → F2) (hj : PTime e j) (hU : Coins e fun a => Submodule.pi Set.univ (U a)) :
    AlikeOn e (fun a => seedAtom (U a)) c μ ν := by
  classical
  have split (a) := Compression.seenOn_extend (U := U a) (inj a)
  have : PTime (ext e fun a => (I a → Table (X a)) × (I' a → Table (X a))) fun p =>
    Function.extend (j p.1) p.2.1 p.2.2 := .extend hj.weaken (fun _ => inj _) PTime.var.fst PTime.var.snd
  have : PTime (ext e fun a => I' a → Table (X a)) fun p => zeros p.2 := by
    have := (PTime.var (e := e) (ι := fun a => I' a → Table (X a))).listed
    unfold zeros
    ptime
  exact Secure.reduction h _ (fun p _ => p) _ (fun _ => split ..) fun _ => split ..

end AlikeOn
end NoAdvice
