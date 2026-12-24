import LossyFunctions.OneShot.Bloating
import LossyFunctions.OneShot.Planting
import LossyFunctions.OneShot.Shifting
import LossyFunctions.Setting.Permutations
import LossyFunctions.Sorting.Involutions

/-!
# No attacker finds two points of one coset

The paper substitutes its claw-free function into Shmueli and Zhandry's proof. Here the proof is given in full, and it
is shorter than theirs because the function has a disjoint mode. After the dual has been bloated by `α`, it suffices
that the attacker never finds two points whose positions differ by a vector `Δ` with `Δ ⬝ᵥ α = 1`. The three changes of
the file `Planting` are absorbed by the output permutation, the input permutation and the pseudorandom function. The
programs then use the claw-free function without its keys, so it can be switched to the disjoint mode, and there no such
pair of points exists.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Filter Function Matrix Regime

variable [Regime] {s : Scale}

section
variable {K : Index → Type} [∀ i, Bits (K i)] {n N l : Index → ℕ}

@[small_rule] theorem small_dotProduct {f g : ∀ i, K i → Str (l i)} (hf : Small s f) (hg : Small s g) :
    Small s fun i k => f i k ⬝ᵥ g i k := by
  unfold dotProduct
  small

@[small_rule] theorem small_table {P : ∀ i, K i → Str (l i) → Str (N i + l i)}
    {Q : ∀ i, K i → Str (N i + l i) → Str (l i)} {D : ∀ i, K i → Str (N i + l i) → Prop}
    {x : ∀ i, K i → Str (N i + l i)} (hP : Small₂ s P) (hQ : Small₂ s Q) (hD : Small₂ s D) (hx : Small s x) :
    Small s fun i k => table (P i k) (Q i k) (D i k) (x i k) := by small

@[small_rule] theorem small_programs {mix unmix : ∀ i, K i → Point (n i) → Point (n i)}
    {name : ∀ i, K i → Str (n i + 1) → Str (N i)} {unname : ∀ i, K i → Str (N i) → Str (n i + 1)}
    {cosets : ∀ i, K i → Str (N i) → Coset (n i)} {extra : ∀ i, K i → Str (n i) → Prop}
    {x : ∀ i, K i → Named (N i) (n i)} (hn : Poly s n) (hmix : Small₂ s mix) (hunmix : Small₂ s unmix)
    (hname : Small₂ s name) (hunname : Small₂ s unname) (hcosets : Small₂ s cosets) (hextra : Small₂ s extra)
    (hx : Small s x) :
    Small s fun i k => programs (mix i k) (unmix i k) (name i k) (unname i k) (cosets i k) (extra i k) (x i k) := by
  small

end

variable [Attackers] {n c k : Scale} {P : PermutableFamily} {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Coins (K i)]

/-- The claw-free function has keys of `c` bits and is secure. The two permutations and the pseudorandom function of the
scheme are small in a scale `k`, and their errors are small enough for exponentially many hybrids. -/
structure Components (P : PermutableFamily) (n c k : Scale) (π : ∀ i, K i → Equiv.Perm (Point (n i)))
    (σ : ∀ i, K i → Equiv.Perm (Str (nameLength (n i)))) (f : ∀ i, K i → Str (nameLength (n i)) → Coset (n i)) :
    Prop where
  nc : n ≪ c
  ck : c ≤ k
  hides : P.Hides
  modes : ModesAlike P n c
  input : IsPermutable n k π
  output : IsPermutable n k σ
  cosets : IsPRF n k f

namespace Components
variable {π : ∀ i, K i → Equiv.Perm (Point (n i))} {σ : ∀ i, K i → Equiv.Perm (Str (nameLength (n i)))}
  {f : ∀ i, K i → Str (nameLength (n i)) → Coset (n i)} (h : Components P n c k π σ f)
  {W : ∀ i, Table (nameLength (n i)) (n i + (n i + 1)) → ℝ}
include h

theorem small_claw (claw : ∀ i, (Str (c i) × Str (c i)) × Str (c i)) :
    (Small k fun i z => clawProgram P false (n i) (c i) (claw i) z) ∧
      Small₂ k fun i b y => preimage P (n i) (c i) (claw i) b y := by
  have hides : P.Hides := h.hides
  have inner := hides.isPermutable (m := fun i => n i) h.nc (by small)
  have outer := hides.isPermutable (m := fun i => clawLength (n i)) h.nc (by small)
  constructor <;> small [h.nc, h.ck, inner.forward, inner.backward, outer.forward, outer.backward]

theorem small_reference {X : Index → Type} [∀ i, Bits (X i)] {key : ∀ i, X i → K i × K i × K i}
    {extra : ∀ i, X i → Str (n i) → Prop} (hkey : Small k key) (hextra : Small₂ k extra) :
    Small₂ k fun i x => reference (π i (key i x).2.1) (σ i (key i x).1) (f i (key i x).2.2) (extra i x) := by
  small [h.nc, h.ck, h.input.forward, h.input.backward, h.output.forward, h.output.backward, h.cosets.isSmall]

/-! ## The three changes go unnoticed -/

section
variable (hW : Observer k W) (α : ∀ i, Str (n i)) (claw : ∀ i, (Str (c i) × Str (c i)) × Str (c i))
include hW

/-- The output permutation absorbs the exchange of padded strings with labels. -/
theorem near_labelled (a d : ∀ i, K i) :
    (fun i => (unif (K i)).ex fun b => W i (reference (π i (a i)) (σ i b) (f i (d i)) (· = α i))) ~[n]
      fun i => (unif (K i)).ex fun b => W i (labelled P _ _ (claw i) (α i) (π i (a i)) (σ i b) (f i (d i))) := by
  obtain ⟨forward, backward⟩ := h.small_claw claw
  simp only [← programs_relabel]
  exact h.output.involution (by small)
    (F := fun i t => W i (programs (fun x => π i (a i) x) (fun x => (π i (a i)).symm x) (fun z => (t (pad _ z)).2)
      (fun y => unpad (n i) (t y).1) (f i (d i)) (· = α i)))
    (fun g hg => hW _ (by small [h.nc, h.ck, h.input.forward, h.input.backward, h.cosets.isSmall]))
    (fun i => (relabel_involutive (P := P) (n := n i) (K := claw i)).toPerm)
    (show Small k fun i y => relabel P (n i) (c i) (claw i) y by small [h.nc, h.ck])
    (.of_forall fun i => relabel_involutive)

/-- The input permutation absorbs the passage to partners. -/
theorem near_turned (b d : ∀ i, K i) :
    (fun i => (unif (K i)).ex fun a => W i (labelled P _ _ (claw i) (α i) (π i a) (σ i (b i)) (f i (d i)))) ~[n]
      fun i => (unif (K i)).ex fun a => W i (turned P _ _ (claw i) (α i) (π i a) (σ i (b i)) (f i (d i))) := by
  obtain ⟨forward, backward⟩ := h.small_claw claw
  exact h.input.involution (by small)
    (F := fun i t => W i (programs (fun x => (t x).1) (fun x => (t x).2)
      (fun z => (σ i (b i)).symm (label P (n i) (c i) (claw i) z))
      (fun y => unlabel P (n i) (c i) (claw i) (σ i (b i) y)) (f i (d i)) (· = α i)))
    (fun g hg => hW _ (by small [h.nc, h.ck, h.output.forward, h.output.backward, h.cosets.isSmall]))
    (fun i => (turnWhen_involutive (P := P) (K := claw i) (α i)).toPerm)
    (show Small k fun i x => turnWhen P (n i) (c i) (claw i) (α i) x by small [h.nc, h.ck])
    (.of_forall fun i => turnWhen_involutive (α i))

/-- The pseudorandom function absorbs the shift of the cosets. -/
theorem near_planted (a b : ∀ i, K i) :
    (fun i => (unif (K i)).ex fun d => W i (turned P _ _ (claw i) (α i) (π i (a i)) (σ i (b i)) (f i d))) ~[n]
      fun i => (unif (K i)).ex fun d =>
        W i (planted (clawProgram P false (n i) (c i) (claw i)) (α i) (π i (a i)) (σ i (b i)) (f i d)) := by
  obtain ⟨forward, backward⟩ := h.small_claw claw
  simp only [← turned_add_shift]
  exact h.cosets.add (by small) (F := fun i cosets => W i (turned P _ _ (claw i) (α i) (π i (a i)) (σ i (b i)) cosets))
    (fun g hg => hW _ (by small [h.nc, h.ck, h.input.forward, h.input.backward, h.output.forward, h.output.backward]))
    (by small [h.nc, h.ck, h.output.forward])

end

/-- The planted programs can be built from the table of the claw-free function, so its mode can be switched. -/
theorem alike_modes (hW : Observer k W) (α : ∀ i, Str (n i)) :
    let mean (mode i) := (unif _).ex fun claw => (unif (K i × K i × K i)).ex fun key =>
      W i (planted (clawProgram P mode (n i) (c i) claw) (α i) (π i key.2.1) (σ i key.1) (f i key.2.2))
    Alike (mean true) (mean false) := by
  refine h.modes (fun i F => (unif (K i × K i × K i)).ex fun key =>
    W i (planted F (α i) (π i key.2.1) (σ i key.1) (f i key.2.2))) fun {X} _ _ F hF => ?_
  have := hW (fun i (p : X i × K i × K i × K i) => planted (F i p.1) (α i) (π i p.2.2.1) (σ i p.2.1) (f i p.2.2.2))
    (by small [h.nc, h.ck, h.input.forward, h.input.backward, h.output.backward, h.cosets.isSmall])
  exact Estimable.average (R := fun i => K i × K i × K i)
    (φ := fun i x key => W i (planted (F i x) (α i) (π i key.2.1) (σ i key.1) (f i key.2.2))) (this.mono h.ck)

/-- **The bloated programs look like programs with the disjoint mode planted in them.** -/
theorem alike_planted (hW : Observer k W) (α : ∀ i, Str (n i)) :
    Alike (fun i => (unif (K i × K i × K i)).ex fun key =>
        W i (reference (π i key.2.1) (σ i key.1) (f i key.2.2) (· = α i)))
      fun i => (unif _).ex fun claw => (unif (K i × K i × K i)).ex fun key =>
        W i (planted (clawProgram P true (n i) (c i) claw) (α i) (π i key.2.1) (σ i key.1) (f i key.2.2)) := by
  refine Alike.symm ((h.alike_modes hW α).trans (Near.alike (s := n) (Near.ex_const _ fun claw => .symm ?_)))
  simp only [ex_unif_pair]
  calc (fun i => (unif (K i)).ex fun b => (unif (K i)).ex fun a => (unif (K i)).ex fun d =>
          W i (reference (π i a) (σ i b) (f i d) (· = α i)))
    _ ~[n] fun i => (unif (K i)).ex fun b => (unif (K i)).ex fun a => (unif (K i)).ex fun d =>
          W i (labelled P _ _ (claw i) (α i) (π i a) (σ i b) (f i d)) :=
        .ex_inner fun a => .ex_inner fun d => h.near_labelled hW α claw a d
    _ ~[n] fun i => (unif (K i)).ex fun b => (unif (K i)).ex fun a => (unif (K i)).ex fun d =>
          W i (turned P _ _ (claw i) (α i) (π i a) (σ i b) (f i d)) :=
        .ex _ fun b => .ex_inner fun d => h.near_turned hW α claw b d
    _ ~[n] fun i => (unif (K i)).ex fun b => (unif (K i)).ex fun a => (unif (K i)).ex fun d =>
          W i (planted (clawProgram P false (n i) (c i) (claw i)) (α i) (π i a) (σ i b) (f i d)) :=
        .ex _ fun b => .ex _ fun a => h.near_planted hW α claw a b

/-- A reduction that is given only the extra test can draw the keys and run an experiment on the programs. -/
theorem experiment {B : ∀ i, Table (nameLength (n i)) (n i + (n i + 1)) → Law (Str (n i))} (hB : Experiment k B) :
    Experiment c fun i extra => (unif (K i × K i × K i)).bind fun key =>
      B i (reference (π i key.2.1) (σ i key.1) (f i key.2.2) extra) := by
  intro X _ _ g hg
  have keys : Short k K := h.input.forward.dom.left
  have := hB (fun i (p : X i × K i × K i × K i) => reference (π i p.2.2.1) (σ i p.2.1) (f i p.2.2.2) (g i p.1))
    (h.small_reference (X := fun i => X i × K i × K i × K i) (key := fun _ p => p.2) (extra := fun i p => g i p.1)
      (by small [h.ck]) (by small [h.ck]))
  exact Simulable.average (Z := fun i => K i × K i × K i)
    (μ := fun i x key => B i (reference (π i key.2.1) (σ i key.1) (f i key.2.2) (g i x))) (this.mono h.ck)

/-- **It is hard to find two inputs with the same name,** even for an attacker who holds all three
programs. -/
theorem no_collision {A : ∀ i, Table (nameLength (n i)) (n i + (n i + 1)) → Law (Point (n i) × Point (n i))}
    (hA : Experiment k A) :
    Alike (fun i => (unif (K i × K i × K i)).ex fun key =>
      let t := reference (π i key.2.1) (σ i key.1) (f i key.2.2) fun _ => False
      (A i t).pr fun x => difference t x ≠ 0) fun _ => 0 := by
  have samples : Experiment k fun i t => (A i t).map (difference t) := fun g hg =>
    (hA g hg).map (f := fun i key x => difference (g i key) x) (by small)
  have bloat := h.modes.bloat h.nc.le
    (μ := fun i extra => (unif (K i × K i × K i)).bind fun key =>
      let t := reference (π i key.2.1) (σ i key.1) (f i key.2.2) extra
      (A i t).map (difference t))
    (h.experiment (B := fun i t => (A i t).map (difference t)) samples)
  simp only [Law.pr_bind, Law.pr_map] at bloat
  refine bloat fun α => ?_
  have switch := h.alike_planted (W := fun i t => ((A i t).map (difference t)).pr (· ⬝ᵥ α i ≠ 0))
    (fun g hg => (samples g hg).pr (by small)) α
  have never (i claw) :=
    difference_planted (F := clawProgram P true (n i) (c i) claw) fun _ _ e => (clawProgram_eq_iff.1 e).1 rfl
  simpa only [Law.pr_map, never, ne_self_iff_false, Law.pr_false, Law.ex_const] using switch

end Components

end LossyFunctions.OneShot
