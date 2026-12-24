import SpnFromLpn.Feistel.Network
import Shared.Cryptography.Pseudorandom.Basic

/-!
# Permutations that an attacker can compute for itself

Once its keys are fixed, a keyed circuit is a small Boolean circuit, and so is its inverse. Putting such permutations
before and after a strong pseudorandom permutation does no harm.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Equiv

variable {X Y Z V W : Type} [Bits X] [Bits Y] [Bits Z] {s t S S' : ℕ} {ε ε' : ℝ}

/-- Circuits of `s` gates compute `π` and its inverse. -/
structure Cheap (s : ℕ) (π : X ≃ Y) : Prop where
  forward : HasCirc ⇑π s
  backward : HasCirc ⇑π.symm s

/-- All the values of a random permutation are cheap. -/
def AlwaysCheap (s : ℕ) (μ : Law (Perm X)) : Prop := ∀ π ∈ μ.support, Cheap s π

theorem Cheap.mono {π : X ≃ Y} (h : Cheap s π) (le : s ≤ t) : Cheap t π := ⟨h.1.mono le, h.2.mono le⟩
theorem Cheap.symm {π : X ≃ Y} (h : Cheap s π) : Cheap s π.symm := ⟨h.2, h.1⟩
theorem Cheap.one : Cheap s (1 : Perm X) := ⟨IsProj.id.hasCirc, IsProj.id.hasCirc⟩

theorem Cheap.trans {π : X ≃ Y} {σ : Y ≃ Z} (hπ : Cheap s π) (hσ : Cheap t σ) : Cheap (s + t) (π.trans σ) :=
  ⟨(hσ.1.comp hπ.1).mono (by omega), hπ.2.comp hσ.2⟩

theorem Cheap.mul {π σ : Perm X} (hπ : Cheap s π) (hσ : Cheap t σ) : Cheap (s + t) (π * σ) :=
  (hσ.trans hπ).mono (by omega)

theorem AlwaysCheap.mono {μ : Law (Perm X)} (h : AlwaysCheap s μ) (le : s ≤ t) : AlwaysCheap t μ :=
  fun π hπ => (h π hπ).mono le

theorem AlwaysCheap.one : AlwaysCheap s (1 : Law (Perm X)) := fun _ h => mem_support_one.1 h ▸ Cheap.one

theorem AlwaysCheap.mul {μ ν : Law (Perm X)} (hμ : AlwaysCheap s μ) (hν : AlwaysCheap t ν) :
    AlwaysCheap (s + t) (μ * ν) := fun _ h => by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul.1 h
  exact (hμ a ha).mul (hν b hb)

theorem AlwaysCheap.map {μ : Law (Perm X)} (h : AlwaysCheap s μ) {f : Perm X → Perm Y}
    (hf : ∀ π, Cheap s π → Cheap t (f π)) : AlwaysCheap t (μ.map f) := fun _ hσ => by
  obtain ⟨π, hπ, rfl⟩ := Law.mem_support_map.1 hσ
  exact hf π (h π hπ)

/-! ## Keyed circuits are cheap -/

theorem KeyedGate.cheap_perm [Finite W] (g : KeyedGate W) (k : F2 × F2) : Cheap 2 (g.perm k) := by
  classical
  by_cases valid : g.Valid
  · have product : HasCirc (fun x : W → F2 => (x g.fst + k.1) * (x g.snd + k.2)) 1 :=
      IsProj.op (fun a b => (a + k.1) * (b + k.2)) (IsProj.apply g.fst) (IsProj.apply g.snd)
    have old : HasCirc (fun x : W → F2 => x g.target) 0 := (IsProj.apply g.target).hasCirc
    have write : HasCirc (fun p : (W → F2) × F2 => Function.update p.1 g.target p.2) 0 := IsProj.hasCirc (by fun_prop)
    have circ : HasCirc ⇑(g.perm k) 2 := ((HasCirc.op (· + ·) old product).share write).congr fun x => by
      funext w
      by_cases h : w = g.target
      · simp [h, perm_apply_target valid]
      · simp [h, perm_apply_of_ne h]
    exact ⟨circ, circ⟩
  · exact perm_of_not_valid valid k ▸ Cheap.one

theorem alwaysCheap_run [Finite W] (c : KeyedCircuit W) : AlwaysCheap (2 * c.length) (run c) := by
  induction c with
  | nil => exact .one
  | cons g c ih =>
    refine ih.mul (t := 2) fun π h => ?_
    obtain ⟨k, rfl⟩ := mem_support_law.1 h
    exact g.cheap_perm k

theorem cheap_addRight [Fintype W] (k : W → F2) : Cheap (Fintype.card W) (Equiv.addRight k) :=
  have circ (k : W → F2) : HasCirc (· + k) (Fintype.card W) :=
    (HasCirc.add (s := 0) (t := 0) IsProj.id.hasCirc (IsProj.const k).hasCirc).mono (by simp [len_fun, len_F2])
  ⟨circ k, circ (-k)⟩

/-! ## Cheap permutations around a secure one -/

/-- A query chooses between two circuits by its direction. -/
theorem hasCirc_direction {d : X → Bool} {f g : X → Y} (hd : IsProj d) (hf : HasCirc f s) (hg : HasCirc g s) :
    HasCirc (fun x => if d x then f x else g x) (2 * s + 3 * len Y) := by
  have bit : HasCirc (fun x => if d x then (1 : F2) else 0) 0 := (hd.bit ()).hasCirc
  exact ((bit.ite hf hg).mono (by omega)).congr fun x => by cases d x <;> simp

theorem IsStrong.mono [Finite W] {μ : Law (Perm (W → F2))} (h : IsStrong μ S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    IsStrong μ S' ε' := OracleIndist.mono h hS hε

/-- Fixed cheap bijections may come before and after the cipher, even if they rename its wires. -/
theorem IsStrong.between [Fintype V] [Fintype W] {μ : Law (Perm (V → F2))} (h : IsStrong μ S ε)
    {a : (W → F2) ≃ (V → F2)} {b : (V → F2) ≃ (W → F2)} (ha : Cheap s a) (hb : Cheap s b)
    (hS : S' * (4 * s + 4 * Fintype.card V + 3 * Fintype.card W + 1) ≤ S) :
    IsStrong (μ.map fun π => (a.trans π).trans b) S' ε := by
  have before : HasCirc (fun q : Bool × (W → F2) => (q.1, if q.1 then a q.2 else b.symm q.2)) _ :=
    HasCirc.prodMk (s := 0) IsProj.id.fst.hasCirc
      (hasCirc_direction IsProj.id.fst (ha.1.comp_proj IsProj.id.snd) (hb.2.comp_proj IsProj.id.snd))
  have after : HasCirc (fun p : (Bool × (W → F2)) × (V → F2) => if p.1.1 then b p.2 else a.symm p.2) _ :=
    hasCirc_direction IsProj.id.fst.fst (hb.1.comp_proj IsProj.id.snd) (ha.2.comp_proj IsProj.id.snd)
  have simulated := OracleIndist.map (S' := S') h
    ((HasOracleCirc.query.comp before.hasOracleCirc).share after.hasOracleCirc)
    (hS.trans' (Nat.mul_le_mul_left _ (by simp only [len_fun, len_F2]; omega)))
  have uniform : (law fun π : Perm (V → F2) => bothWays ((a.trans π).trans b)) = idealPermutation (W → F2) :=
    law_equiv (Equiv.equivCongr a.symm b) bothWays
  rw [idealPermutation, Law.map_map, law_map] at simulated
  rw [IsStrong, ← uniform, Law.map_map]
  refine (congrArg₂ (OracleIndist S' ε) (Law.map_congr _ fun π => ?_) (law_congr fun π => ?_)).mp simulated <;>
    exact funext fun ⟨d, x⟩ => by cases d <;> rfl

/-- The same for independent random permutations. -/
theorem IsStrong.mul_mul [Fintype W] {α μ β : Law (Perm (W → F2))} (h : IsStrong μ S ε) (hα : AlwaysCheap s α)
    (hβ : AlwaysCheap s β) (hS : S' * (4 * s + 7 * Fintype.card W + 1) ≤ S) : IsStrong (α * μ * β) S' ε := by
  intro D hD
  have fixed (a) (ha : a ∈ α.support) (b) (hb : b ∈ β.support) := abs_le.1 <|
    h.between (hβ b hb) (hα a ha) (hS.trans' (Nat.mul_le_mul_left S' (by omega))) D hD
  have mixture (c : ℝ) : (((α * μ * β).map bothWays).pr fun O => D O = 1) - c =
      β.ex fun b => α.ex fun a => (μ.pr fun π => D (bothWays (a * π * b)) = 1) - c := by
    simp only [Law.ex_sub, Law.ex_const]
    rw [Law.pr_map, pr_mul']
    rfl
  rw [mixture, abs_le]
  exact ⟨β.const_le_ex_support fun b hb => α.const_le_ex_support fun a ha => (fixed a ha b hb).1,
    β.ex_le_const_support fun b hb => α.ex_le_const_support fun a ha => (fixed a ha b hb).2⟩

end SpnFromLpn
