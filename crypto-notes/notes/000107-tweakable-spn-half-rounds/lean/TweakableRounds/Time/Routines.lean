import TweakableRounds.Time.Circuits

/-!
# Circuits that look up entries of the S-boxes

Before the reduction has decided how to play each S-box, it is a circuit with `r` oracles. Its lookups are counted for each S-box apart.
-/

noncomputable section
namespace TweakableRounds
open Complexity Cryptography Equiv

variable {X : Type} [Bits X] {r : ℕ}

/-- A circuit with `t` gates, and with at most `m k` lookups in S-box `k`, computes the value `v S`. -/
inductive Calls : (Fin r → ℕ) → ℕ → ∀ {Y : Type} [Bits Y], ((Fin r → Perm X) → Y) → Prop
  | start {m t} : Calls m t fun _ => ()
  | gates {m t s} {Y Z : Type} [Bits Y] [Bits Z] {v : (Fin r → Perm X) → Y} {f : Y → Z} :
      Calls m t v → HasCirc f s → Calls m (t + s) fun S => f (v S)
  | lookup {m t} {Y : Type} [Bits Y] {v : (Fin r → Perm X) → Y × Bool × X} (k : Fin r) :
      Calls m t v → Calls (m + Pi.single k 1) t fun S => ((v S).1, bothWays (S k) (v S).2)

variable {Y Z V : Type} [Bits Y] [Bits Z] [Bits V] {q t t' c c' : ℕ} {m m' : Fin r → ℕ}

namespace Calls
variable {v : (Fin r → Perm X) → Y}

theorem mono (h : Calls m t v) (hm : ∀ k, m k ≤ m' k) (ht : t ≤ t') : Calls m' t' v := by
  have slack (more : Fin r → ℕ) (s : ℕ) : Calls (more + m) (s + t) v := by
    clear hm ht
    induction h with
    | start => exact .start
    | gates _ hf ih => simpa only [add_assoc] using ih.gates hf
    | lookup k _ ih => simpa only [add_assoc] using ih.lookup k
  simpa only [tsub_add_cancel_of_le (Pi.le_def.2 hm), Nat.sub_add_cancel ht] using slack (m' - m) (t' - t)

/-- Rearranging the wires is free. -/
theorem rewire (h : Calls m t v) (f : Y → Z) (free : IsProj f := by fun_prop) : Calls m t fun S => f (v S) :=
  h.gates (free.hasCirc (s := 0))

/-- A circuit that uses only S-box `i` is a circuit with one oracle. -/
theorem exists_within (h : Calls m t v) (i : Fin r) (only : ∀ k, k ≠ i → m k = 0) :
    ∃ u : (Bool × X → X) → Y, Within (m i) t u ∧ v = fun S => u (bothWays (S i)) := by
  induction h with
  | start => exact ⟨_, .start, rfl⟩
  | gates _ hf ih =>
    obtain ⟨u, hu, rfl⟩ := ih only
    exact ⟨_, hu.gates hf, rfl⟩
  | lookup k _ ih =>
    obtain rfl : k = i := by_contra fun other => by simpa using only k other
    obtain ⟨u, hu, rfl⟩ := ih fun j other => Nat.eq_zero_of_add_eq_zero_right (only j other)
    exact ⟨_, hu.query.mono (by simp) le_rfl, rfl⟩

/-- All the S-boxes together are one oracle, which takes the number of the S-box as a part of the query. -/
theorem exists_within_access (h : Calls m t v) :
    ∃ u : (Fin r × Bool × X → X) → Y, Within (∑ k, m k) t u ∧ v = fun S => u (access S) := by
  induction h with
  | start => exact ⟨_, .start, rfl⟩
  | gates _ hf ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    exact ⟨_, hu.gates hf, rfl⟩
  | @lookup _ _ Y _ _ k _ ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    have named : IsProj fun p : Y × Bool × X => (p.1, k, p.2) := by fun_prop
    exact ⟨_, (hu.gates (named.hasCirc (s := 0))).query.mono (by simp [Finset.sum_add_distrib]) le_rfl, rfl⟩

end Calls

/-- Any circuit can apply `f S` to a part of what it holds, at the price of `c` gates and `m k` lookups in S-box `k`. -/
def Routine (m : Fin r → ℕ) (c : ℕ) (f : (Fin r → Perm X) → Y → Z) : Prop :=
  ∀ ⦃W : Type⦄ [Bits W] ⦃m₀ t⦄ ⦃v : (Fin r → Perm X) → W × Y⦄,
    Calls m₀ t v → Calls (m₀ + m) (t + c) fun S => ((v S).1, f S (v S).2)

namespace Routine
variable {f f' : (Fin r → Perm X) → Y → Z}

theorem mono (h : Routine m c f) (hm : ∀ k, m k ≤ m' k) (hc : c ≤ c') : Routine m' c' f :=
  fun _ _ _ _ _ hv => (h hv).mono (fun k => Nat.add_le_add_left (hm k) _) (by omega)

theorem congr (h : Routine m c f) (same : ∀ S y, f' S y = f S y) : Routine m c f' :=
  (funext fun S => funext (same S) : f' = f) ▸ h

theorem of_hasCirc {g : Y → Z} (h : HasCirc g c) : Routine 0 c fun _ : Fin r → Perm X => g :=
  fun _ _ _ _ _ hv => (hv.gates ((IsProj.id.fst.hasCirc (s := 0)).prodMk (h.comp_proj IsProj.id.snd))).mono (by simp) (by omega)

theorem lookup (k : Fin r) : Routine (Pi.single k 1) 0 fun S : Fin r → Perm X => bothWays (S k) := fun _ _ _ _ _ hv => hv.lookup k

theorem andThen {g : (Fin r → Perm X) → Z → V} (hf : Routine m c f) (hg : Routine m' c' g) :
    Routine (m + m') (c + c') fun S y => g S (f S y) := fun _ _ _ _ _ hv => by simpa only [add_assoc] using hg (hf hv)

theorem comp_proj (h : Routine m c f) (g : V → Y) (free : IsProj g := by fun_prop) : Routine m c fun S y => f S (g y) :=
  ((of_hasCirc (free.hasCirc (s := 0))).andThen h).mono (by simp) (by simp)

theorem then_gates (h : Routine m c f) {g : Z → V} (hg : HasCirc g c') : Routine m (c + c') fun S y => g (f S y) :=
  h.andThen (of_hasCirc hg)

theorem prodMk {g : (Fin r → Perm X) → Y → V} (hf : Routine m c f) (hg : Routine m' c' g) :
    Routine (m + m') (c + c') fun S y => (f S y, g S y) := fun _ _ _ _ _ hv => by
  have first := hf (hv.rewire fun p => (p, p.2))
  have second := hg (first.rewire fun p => (p, p.1.2))
  simpa only [add_assoc] using second.rewire fun p => (p.1.1.1, p.1.2, p.2)

theorem pi {w : ℕ} {f : Fin w → (Fin r → Perm X) → Y → Z} (h : ∀ a, Routine m 0 (f a)) :
    Routine (fun k => w * m k) 0 fun S y a => f a S y := by
  induction w with
  | zero => exact ((of_hasCirc (IsProj.const Fin.elim0).hasCirc).mono (by simp) le_rfl).congr fun _ _ => funext fun a => a.elim0
  | succ w ih =>
    refine ((((h 0).prodMk (ih fun a => h a.succ)).then_gates ((IsProj.id.fst.cons IsProj.id.snd).hasCirc (s := 0))).mono
      (fun k => by simp [Nat.succ_mul, add_comm]) le_rfl).congr fun S y => funext fun a => ?_
    cases a using Fin.cases <;> rfl

end Routine

/-- Answer each query of a circuit with a routine. -/
theorem Within.calls {v : (Y → Z) → V} (h : Within q t v) {f : (Fin r → Perm X) → Y → Z} (answer : Routine m c f) :
    Calls (fun k => m k * q) (t + c * q) fun S => v (f S) := by
  induction h with
  | start => exact .start
  | gates _ hf ih => exact (ih.gates hf).mono (fun _ => le_rfl) (by omega)
  | query _ ih => exact (answer ih).mono (fun _ => le_rfl) (Nat.add_assoc ..).le

end TweakableRounds
