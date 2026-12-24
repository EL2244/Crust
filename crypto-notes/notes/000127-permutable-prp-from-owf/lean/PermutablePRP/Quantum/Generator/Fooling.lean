import PermutablePRP.Background.Hybrid
import Shared.Cryptography.OneWay.ManyBits
import Shared.Cryptography.Pseudorandom.Stream

/-!
# Hybrid arguments about one fixed test

The test `D` is a black box, of which we know only the probability `D y` that it accepts `y`. A hybrid argument does nothing
but put classical circuits in front of it.
-/

noncomputable section
namespace PermutablePRP.BlackBox
open Complexity Cryptography Finset Function

variable {X Y Z Ω : Type} [Bits X] [Bits Y] [Bits Z] {D : Y → ℝ} {s s' t : ℕ} {ε δ : ℝ} {μ ν π : Law X}

/-- Whatever circuit of size `s` is put in front of `D`, it tells `μ` from `ν` with advantage at most `ε`. -/
def Fools (D : Y → ℝ) (s : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ f : X → Y, HasCirc f s → |(μ.map f).ex D - (ν.map f).ex D| ≤ ε

/-- The second component looks uniform, given the first. -/
def FoolsGiven [Finite Z] [Nonempty Z] (D : Y → ℝ) (s : ℕ) (ε : ℝ) (μ : Law (X × Z)) : Prop :=
  Fools D s ε μ ((μ.map Prod.fst).prod (unif Z))

namespace Fools

theorem of_eq (h : μ = ν) : Fools D s 0 μ ν := fun _ _ => by simp [h]

theorem of_close (between : ∀ y, 0 ≤ D y ∧ D y ≤ 1) (h : Close ε μ ν) : Fools D s ε μ ν := fun f _ =>
  (h.map f).abs_ex_sub_le (fun y => (between y).1) fun y => (between y).2

theorem mono (h : Fools D s ε μ ν) (hs : s' ≤ s) (hε : ε ≤ δ) : Fools D s' δ μ ν := fun f hf => (h f (hf.mono hs)).trans hε

theorem trans (h : Fools D s ε μ ν) (h' : Fools D s δ ν π) : Fools D s (ε + δ) μ π :=
  fun f hf => (abs_sub_le _ _ _).trans (add_le_add (h f hf) (h' f hf))

theorem map (h : Fools D s ε μ ν) {g : X → Z} (hg : HasCirc g t) (le : s' + t ≤ s) : Fools D s' ε (μ.map g) (ν.map g) :=
  fun _ hf => h _ ((hf.comp hg).mono le)

theorem map_proj (h : Fools D s ε μ ν) {g : X → Z} (hg : IsProj g) : Fools D s ε (μ.map g) (ν.map g) :=
  h.map (t := 0) hg.hasCirc le_rfl

theorem bind (ρ : Law Ω) {μ ν : Ω → Law X} (h : ∀ ω, Fools D s ε (μ ω) (ν ω)) : Fools D s ε (ρ.bind μ) (ρ.bind ν) :=
  fun f hf => ρ.abs_ex_sub_le_const fun ω => h ω f hf

theorem chain {H : ℕ → Law X} : ∀ {n : ℕ}, (∀ i < n, Fools D s ε (H (i + 1)) (H i)) → Fools D s (n * ε) (H n) (H 0)
  | 0, _ => (of_eq rfl).mono le_rfl (by simp)
  | n + 1, h => ((h n n.lt_succ_self).trans (chain fun i hi => h i (Nat.lt_succ_of_lt hi))).mono le_rfl
      (by push_cast; linarith)

/-- Independent samples are replaced one at a time. -/
theorem pi {ι : Type} [Fintype ι] {μ ν : ι → Law X} (h : ∀ i, Fools D s ε (μ i) (ν i)) :
    Fools D s (Fintype.card ι * ε) (Law.pi μ) (Law.pi ν) := by
  classical
  exact fun f hf => abs_ex_pi_sub_le (D := fun x => D (f x)) fun x i => (h i).map_proj (g := fun y => update x i y) (by fun_prop) f hf

/-- A rearrangement that keeps uniform strings uniform also keeps pseudorandom strings pseudorandom. -/
theorem rearrange [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] (h : Fools D s ε μ (unif X)) {g : X → Z} (hg : IsProj g)
    (bijective : Bijective g) : Fools D s ε (μ.map g) (unif Z) := law_bijective bijective ▸ h.map_proj hg

/-- A generator that gains one bit gives `m` bits when it is iterated on its state. -/
theorem stream [Finite X] [Nonempty X] {G : X → X × F2} (h : Fools D s ε (law G) (unif _)) (circ : HasCirc G t) {m : ℕ}
    (le : s' + m * t ≤ s) : Fools D s' (m * ε) (law (stream G m)) (unif _) := by
  induction m with
  | zero => exact (of_eq (Subsingleton.elim _ _)).mono le_rfl (by simp)
  | succ m ih =>
    have le : s' + m * t ≤ s := le_trans (by rw [add_one_mul]; omega) le
    have first := h.map (s' := s') (g := fun p => (p.2, Cryptography.stream G m p.1))
      ((IsProj.id.snd.hasCirc (s := 0)).prodMk ((hasCirc_stream circ).comp_proj IsProj.id.fst)) (by omega)
    have others : Fools D s' (m * ε) (law fun p : X × F2 => (p.2, Cryptography.stream G m p.1)) (unif _) := by
      rw [law_prod', unif_prod]
      exact bind _ fun b => (ih le).map_proj (g := fun z => (b, z)) (by fun_prop)
    rw [funext stream_succ]
    exact ((first.trans others).rearrange (g := fun p : F2 × Str m => (Fin.cons p.1 p.2 : Str (m + 1))) (by fun_prop)
      (Fin.consEquiv fun _ => F2).bijective).mono le_rfl (by push_cast; linarith)

end Fools

/-- A list of blocks looks uniform if each block does, given the earlier ones. -/
theorem foolsGiven_of_blocks [Finite Z] [Zero Z] {L : ℕ} {μ : Law Ω} {x : Ω → X} {z : Ω → Fin L → Z}
    (h : ∀ i : Fin L, FoolsGiven D s ε (μ.map fun ω => ((x ω, entriesBefore i (z ω)), z ω i))) :
    FoolsGiven D s (L * ε) (μ.map fun ω => (x ω, z ω)) := by
  let H (t : ℕ) : Law (X × (Fin L → Z)) :=
    (unif (Fin L → Z)).bind fun u => μ.map fun ω => (x ω, fun j => if j.val < t then z ω j else u j)
  have step (i : Fin L) : Fools D s ε (H (i + 1)) (H i) := by
    simp only [H]
    conv_rhs => rw [Cryptography.unif_bind_update i]
    refine Fools.bind _ fun u => ?_
    convert Fools.map_proj (h i)
      (g := fun p => (p.1.1, fun j : Fin L => if j.val < i then p.1.2 j else if j = i then p.2 else u j))
      (by fun_prop) using 1
    · refine μ.map_congr fun ω => Prod.ext rfl (funext fun j => ?_)
      simp only [entriesBefore]
      grind
    · refine (Law.bind_comm _ _ _).trans ?_
      simp only [Law.prod, Law.bind_map, Law.map_map, Law.map_bind, Law.bind_pure_comp]
      refine μ.bind_congr fun ω => Law.map_congr _ fun b => congrArg (Prod.mk _) (funext fun j => ?_)
      simp only [entriesBefore, update_apply]
      grind
  have all := Fools.chain (H := H) (n := L) fun i hi => step ⟨i, hi⟩
  have last : H L = μ.map fun ω => (x ω, z ω) := by simp [H]
  have first : H 0 = (μ.map x).prod (unif _) := by
    simp only [H, Nat.not_lt_zero, ite_false]
    exact Law.bind_comm _ μ fun u ω => Law.pure (x ω, u)
  rwa [last, first] at all

end PermutablePRP.BlackBox
