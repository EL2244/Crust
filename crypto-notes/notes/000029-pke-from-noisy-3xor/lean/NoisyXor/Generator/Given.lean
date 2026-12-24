import NoisyXor.Notions
import Shared.Cryptography.ExtraGates.Probabilistic

/-! # Rules for outputs that look uniform, given a public value -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

variable {G : GateSet} {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {s s' t : ℕ} {ε δ : ℝ} {pub : Law X} {out out' : X → Law Y}

/-- The size of a circuit that looks up its answer in a table. It serves for every map from `X` to `Y`, even a random one. -/
def tableSize (X Y : Type) [Bits X] [Fintype X] [Bits Y] : ℕ := Fintype.card X * (len X + 2 * len Y)

theorem tableSize_le [Fintype X] [Faithful X] {a : ℕ} (hX : len X ≤ a) (hY : len Y ≤ a) :
    tableSize X Y ≤ 2 ^ (2 * a + 2) := by
  have : a < 2 ^ a := Nat.lt_two_pow_self
  calc _ ≤ 2 ^ a * (4 * 2 ^ a) := Nat.mul_le_mul (card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos hX)) (by omega)
    _ = _ := by ring

theorem hasProbCirc_table [Fintype X] [Faithful X] (k : X → Law Y) : HasProbCirc G k (tableSize X Y) := .table k

/-- A family of pairs, as a pair of families. -/
abbrev unzip {I A B : Type} : (I → A × B) → (I → A) × (I → B) := Equiv.arrowProdEquivProdArrow I _ _

theorem joint_iid {A B : Type} (pub : Law A) (out : A → Law B) (I : Type) [Finite I] :
    ((joint pub out).iid I).map unzip = joint (pub.iid I) fun a => Law.pi fun i => out (a i) := by
  refine (congrArg (Law.map · unzip) (Law.pi_bind (fun _ : I => pub) fun _ a => (out a).map (Prod.mk a))).trans ?_
  exact Law.bind_congr (pub.iid I) fun a =>
    congrArg (Law.map · unzip) (Law.pi_map (fun i => out (a i)) fun i => Prod.mk (a i))

/-- Post-processing of the output by a circuit that also reads the public value. -/
theorem joint_bind_indist (h : joint pub out ≈[G; s + t, ε] joint pub out') {k : X → Y → Law Z}
    (circ : HasProbCirc G (fun p : X × Y => k p.1 p.2) t) :
    joint pub (fun x => (out x).bind (k x)) ≈[G; s, ε] joint pub fun x => (out' x).bind (k x) :=
  h.bind_circ (circ.map_proj (g := fun (p : X × Y) (z : Z) => (p.1, z)) (by fun_prop)) le_rfl

namespace LooksUniformGiven
variable [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]

theorem mono (h : LooksUniformGiven G s ε pub out) (hs : s' ≤ s) (hε : ε ≤ δ) : LooksUniformGiven G s' δ pub out :=
  IndistWith.mono h hs hε

theorem congr (h : LooksUniformGiven G s ε pub out) (e : ∀ x, out' x = out x) : LooksUniformGiven G s ε pub out' :=
  (funext e : out' = out) ▸ h

theorem of_eq (e : ∀ x, out x = unif Y) : LooksUniformGiven G s 0 pub out :=
  congr (out := fun _ => unif Y) (IndistWith.refl _) e

/-- Output bits may be dropped or rearranged. -/
theorem map (h : LooksUniformGiven G s ε pub out) {f : Y → Z} (wires : IsProj f) (onto : law f = unif Z) :
    LooksUniformGiven G s ε pub fun x => (out x).map f := by
  rw [LooksUniformGiven, ← onto]
  exact IndistWith.map_proj h (f := fun p => (p.1, f p.2)) (IsProj.id.fst.prodMk (wires.comp IsProj.id.snd))

/-- A mixture of outputs that look uniform. -/
theorem mix {Ξ : Type} (ρ : Law Ξ) {out : Ξ → X → Law Y} (h : ∀ ξ, LooksUniformGiven G s ε pub (out ξ)) :
    LooksUniformGiven G s ε pub fun x => ρ.bind (out · x) := by
  have mixed := IndistWith.bind ρ h
  rw [Law.bind_const] at mixed
  unfold joint at mixed
  rwa [Law.bind_comm] at mixed

theorem of_close (h : LooksUniformGiven G s ε pub out) (close : ∀ x, Close δ (out' x) (out x)) :
    LooksUniformGiven G s (ε + δ) pub out' :=
  ((Close.bind pub fun x => (close x).map (Prod.mk x)).indistWith.trans h).mono le_rfl (add_comm δ ε).le

/-- Independent outputs may share one public value. They are replaced one at a time, and the reduction computes the
others. -/
theorem iid (J : Type) [Fintype J] (h : LooksUniformGiven G (s + Fintype.card J * t) ε pub out)
    (circ : HasProbCirc G out t) : LooksUniformGiven G s (Fintype.card J * ε) pub fun x => (out x).iid J := by
  classical
  let rows (U : Finset J) (x : X) (j : J) : Law Y := if j ∈ U then out x else unif Y
  have step (a : J) (U : Finset J) (new : a ∉ U) :
      joint pub (fun x => Law.pi (rows (insert a U) x)) ≈[G; s, ε] joint pub fun x => Law.pi (rows U x) := by
    have others : HasProbCirc G (fun p : X × Y => Law.pi (rows U p.1)) (Fintype.card J * t) := .pi fun j => by
      by_cases real : j ∈ U
      · simpa only [rows, ite_eq_left real] using circ.comp_proj (IsProj.id (α := X × Y)).fst
      · simpa only [rows, ite_eq_right real] using HasProbCirc.const (unif Y)
    have placed := joint_bind_indist (out' := fun _ => unif Y) h
      (k := fun x y => (Law.pi (rows U x)).map (Function.update · a y))
      (others.map_proj (g := fun p r => Function.update r a p.2) (IsProj.update a IsProj.id.snd IsProj.id.fst.snd))
    have put (x : X) (ν : Law Y) : (ν.bind fun y => (Law.pi (rows U x)).map (Function.update · a y)) =
        Law.pi (Function.update (rows U x) a ν) := by
      rw [Law.pi_update]
      exact Law.bind_comm _ _ _
    have real (x : X) : Function.update (rows U x) a (out x) = rows (insert a U) x :=
      funext fun j => by rcases eq_or_ne j a with rfl | ne; exacts [by simp [rows], by simp [rows, ne]]
    have ideal (x : X) : Function.update (rows U x) a (unif Y) = rows U x :=
      funext fun j => by rcases eq_or_ne j a with rfl | ne; exacts [by simp [rows, new], by simp [ne]]
    simpa only [put, real, ideal] using placed
  have hybrid := IndistWith.chain_insert (fun _ => 0) (H := fun U => joint pub fun x => Law.pi (rows U x))
    (e := fun _ => ε) (fun a U new _ => step a U new) Finset.univ
  simp only [rows, Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hybrid
  rwa [LooksUniformGiven, unif_fun]

end LooksUniformGiven

end NoisyXor
