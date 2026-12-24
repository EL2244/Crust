import Shared.Cryptography.Pseudorandom.Stream

/-!
# Hybrid arguments against one fixed test

Most steps in the constructions of a generator and of a permutable family run the distinguisher once, behind a classical
circuit. They hold for any distinguisher at all, and so for a quantum one.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Finset Function

variable {X Y Z Ω : Type} [Bits X] [Bits Y] [Bits Z] {D : Z → Law F2} {s s' t : ℕ} {ε δ : ℝ} {μ ν π : Law X}

/-- The test `D`, behind any classical circuit of size `s`, tells `μ` from `ν` with advantage at most `ε`. -/
def Fools (D : Z → Law F2) (s : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ g : X → Z, HasCirc g s → |(μ.ex fun x => (D (g x)).pr (· = 1)) - ν.ex fun x => (D (g x)).pr (· = 1)| ≤ ε

namespace Fools

theorem of_close (h : Close ε μ ν) : Fools D s ε μ ν := fun _ _ =>
  h.abs_ex_sub_le (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _

theorem refl (μ : Law X) : Fools D s 0 μ μ := fun _ _ => by simp
theorem symm (h : Fools D s ε μ ν) : Fools D s ε ν μ := fun g hg => (abs_sub_comm _ _).trans_le (h g hg)

theorem trans (h : Fools D s ε μ ν) (h' : Fools D s δ ν π) : Fools D s (ε + δ) μ π := fun g hg =>
  (abs_sub_le _ _ _).trans (add_le_add (h g hg) (h' g hg))

theorem mono (h : Fools D s ε μ ν) (hs : s' ≤ s) (he : ε ≤ δ) : Fools D s' δ μ ν := fun g hg => (h g (hg.mono hs)).trans he

theorem map (h : Fools D s ε μ ν) {f : X → Y} (hf : HasCirc f t) (hs : s' + t ≤ s) : Fools D s' ε (μ.map f) (ν.map f) :=
  fun g hg => h (fun x => g (f x)) ((hg.comp hf).mono hs)

theorem map_proj (h : Fools D s ε μ ν) {f : X → Y} (hf : IsProj f) : Fools D s ε (μ.map f) (ν.map f) :=
  h.map (t := 0) hf.hasCirc le_rfl

theorem bind (ρ : Law Ω) {f g : Ω → Law X} (h : ∀ ω, Fools D s ε (f ω) (g ω)) : Fools D s ε (ρ.bind f) (ρ.bind g) :=
  fun c hc => ρ.abs_ex_sub_le_const fun ω => h ω c hc

theorem chain {H : ℕ → Law X} {n : ℕ} (h : ∀ i < n, Fools D s ε (H i) (H (i + 1))) : Fools D s (n * ε) (H 0) (H n) := by
  induction n with
  | zero => simpa using refl (H 0)
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).trans (h n n.lt_succ_self)

theorem pi {ι : Type} [Fintype ι] {μ ν : ι → Law X} (h : ∀ i, Fools D s ε (μ i) (ν i)) :
    Fools D s (Fintype.card ι * ε) (Law.pi μ) (Law.pi ν) := by
  classical
  suffices ∀ U : Finset ι, Fools D s (#U * ε) (Law.pi fun i => if i ∈ U then μ i else ν i) (Law.pi ν) by simpa using this univ
  intro U
  induction U using Finset.induction_on with
  | empty => simpa using refl _
  | insert a U new ih =>
    rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul, add_comm]
    refine trans ?_ ih
    let rest (i : ι) := if i ∈ U then μ i else ν i
    have step : Fools D s ε (Law.pi (update rest a (μ a))) (Law.pi (update rest a (ν a))) := by
      rw [Law.pi_update, Law.pi_update]
      exact bind _ fun x => (h a).map_proj (IsProj.update (δ := fun _ => X) a (.const x) .id)
    convert step using 3 with i i <;> rcases eq_or_ne i a with rfl | ne <;> simp [rest, *]

/-- A generator that gains one bit gains any number. -/
theorem stream [Finite X] [Nonempty X] {G : X → X × F2} (h : Fools D s ε (law G) (unif _)) (circ : HasCirc G t) {m : ℕ}
    (hs : s' + m * t ≤ s) : Fools D s' (m * ε) (law (Cryptography.stream G m)) (unif _) := by
  induction m with
  | zero => simpa only [Subsingleton.elim (law (Cryptography.stream G 0)) (unif _), Nat.cast_zero, zero_mul] using refl _
  | succ m ih =>
    have le : s' + m * t ≤ s := le_trans (by rw [add_one_mul]; omega) hs
    have first := h.map (f := fun p => (Fin.cons p.2 (Cryptography.stream G m p.1) : Str (m + 1)))
      (IsProj.comp_circ (g := fun p : Str m × F2 => (Fin.cons p.2 p.1 : Str (m + 1))) (by fun_prop)
        (((hasCirc_stream circ).comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))) le
    have rest := bind (unif F2) fun b => (ih le).map_proj (f := fun v => (Fin.cons b v : Str (m + 1))) (by fun_prop)
    rw [unif_map, law_prod'] at first
    rw [funext stream_succ, ← law_id (Ω := Str (m + 1)), law_finCons fun v : Str (m + 1) => v]
    exact (first.trans rest).mono le_rfl (by push_cast; linarith)

end Fools

end LossyFunctions
