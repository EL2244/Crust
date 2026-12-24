import Shared.Cryptography.Ideal.Simulation
/-!
# What can be computed with few queries

A world `w` determines an oracle `O w`, and an algorithm is to find `f w`. Only its queries are counted.
-/
noncomputable section
namespace OTCombiners
open Cryptography

variable {W W' Q R Q' R' α β : Type} {O : W → Q → R} {f : W → α} {m n : ℕ}

/-- One algorithm, which makes at most `n` queries whatever the answers, finds `f w` from the oracle `O w`. -/
def Computes (O : W → Q → R) (f : W → α) (n : ℕ) : Prop :=
  ∃ A : QueryAlg Q R α, A.AtMost n ∧ ∀ w, A.run (O w) = f w

namespace Computes

theorem mono (h : Computes O f m) (le : m ≤ n) : Computes O f n :=
  let ⟨A, few, run⟩ := h
  ⟨A, few.mono le, run⟩

theorem congr {g : W → α} (h : Computes O f n) (e : ∀ w, f w = g w) : Computes O g n := funext e ▸ h

theorem const (a : α) : Computes O (fun _ => a) n := ⟨.ret a, QueryAlg.atMost_ret a, fun _ => rfl⟩

theorem query (q : Q) : Computes O (fun w => O w q) 1 := ⟨.query q, QueryAlg.atMost_query q, fun _ => rfl⟩

theorem bind {g : α → W → β} (hf : Computes O f m) (hg : ∀ a, Computes O (g a) n) :
    Computes O (fun w => g (f w) w) (m + n) := by
  obtain ⟨A, few, run⟩ := hf
  choose B few' run' using hg
  exact ⟨A.bind B, few.bind few', fun w => by simp [run, run']⟩

theorem map (hf : Computes O f n) (g : α → β) : Computes O (fun w => g (f w)) n :=
  hf.bind (n := 0) (g := fun a _ => g a) fun _ => const _

theorem pair {g : W → β} (hf : Computes O f m) (hg : Computes O g n) : Computes O (fun w => (f w, g w)) (m + n) :=
  hf.bind (g := fun a w => (a, g w)) fun _ => hg.map _

theorem listMap {ι : Type} {f : ι → W → α} (l : List ι) (h : ∀ i, Computes O (f i) n) :
    Computes O (fun w => l.map (f · w)) (l.length * n) := by
  induction l with
  | nil => exact const []
  | cons i l ih => exact (((h i).pair ih).map fun p => p.1 :: p.2).mono (by simp [Nat.succ_mul, Nat.add_comm])

/-- The same algorithm works in fewer worlds. -/
theorem reindex (h : Computes O f n) (φ : W' → W) : Computes (fun w => O (φ w)) (fun w => f (φ w)) n :=
  let ⟨A, few, run⟩ := h
  ⟨A, few, fun _ => run _⟩

/-- Each query to one oracle is answered by `m` queries to another. -/
theorem comp {O' : W → Q' → R'} (h : Computes O f n) (hO : ∀ q, Computes O' (fun w => O w q) m) :
    Computes O' f (n * m) := by
  obtain ⟨A, few, run⟩ := h
  choose B few' run' using hO
  exact ⟨A.subst B, few.subst few', fun w => by simp only [QueryAlg.run_subst, run', run]⟩

/-- Whatever is determined by a known value is known. -/
theorem of_factorsThrough [Nonempty β] {g : W → β} (hf : Computes O f n) (h : g.FactorsThrough f) : Computes O g n := by
  obtain ⟨φ, rfl⟩ := (Function.factorsThrough_iff g).1 h
  exact hf.map φ

/-- Once `f` is known, ask a list of further queries whose answers determine `g`. -/
theorem extend [Nonempty β] {g : W → β} (hf : Computes O f m) (l : α → List Q) (short : ∀ w, (l (f w)).length ≤ n)
    (h : ∀ w w', f w = f w' → (∀ q ∈ l (f w), O w q = O w' q) → g w = g w') : Computes O g (m + n) := by
  have ask (a : α) : Computes O (fun w => (a, ((l a).take n).map (O w))) n :=
    ((listMap ((l a).take n) fun q => query (O := O) q).map (Prod.mk a)).mono (by simp)
  refine (hf.bind ask).of_factorsThrough fun w w' e => ?_
  obtain ⟨same, answers⟩ := Prod.mk.inj e
  rw [← same, List.take_of_length_le (short w)] at answers
  exact h w w' same (List.map_inj_left.1 answers)

end Computes
end OTCombiners
