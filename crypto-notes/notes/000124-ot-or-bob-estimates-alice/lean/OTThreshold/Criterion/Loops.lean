import Shared.Cryptography.Approximate.Loops
import OTThreshold.Background.Tapes

/-! # Randomized loops in polynomial time -/

noncomputable section
namespace OTThreshold.Criterion
open Complexity Cryptography

/-- A uniform number below `2 ^ m`. -/
def randomIndex (m : ℕ) : Law ℕ := law fun ρ : Str m => num ρ

theorem ex_randomIndex (m : ℕ) (φ : ℕ → ℝ) : (randomIndex m).ex φ = (∑ i ∈ Finset.range (2 ^ m), φ i) / 2 ^ m := by
  have : Nonempty (Fin (2 ^ m)) := ⟨⟨0, Nat.two_pow_pos m⟩⟩
  rw [randomIndex, ex_law, ← ex_unif_equiv (binEquiv m), ex_unif, Finset.sum_range, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => congrArg φ (num_bin i.2))

/-- The change in one random step is the total change, divided by the number of steps. -/
theorem ex_randomIndex_step (m : ℕ) (φ : ℕ → ℝ) :
    ((randomIndex m).ex fun i => φ (i + 1) - φ i) = (φ (2 ^ m) - φ 0) / 2 ^ m := by
  rw [ex_randomIndex, Finset.sum_range_sub]

/-- Start from `x`, and take one randomized step for each member of the list. -/
def chain {U X : Type} (step : U → X → Law X) (x : X) (l : List U) : Law X := l.foldlM (fun x u => step u x) x

theorem chain_concat {U X : Type} (step : U → X → Law X) (x : X) (l : List U) (u : U) :
    chain step x (l ++ [u]) = (chain step x l).bind (step u) := List.foldlM_append

/-- A list of `n` members, each of which is drawn in view of those before it. -/
def grow {U : Type} (next : List U → Law U) : ℕ → Law (List U)
  | 0 => .pure []
  | n + 1 => (grow next n).bind fun l => (next l).map fun u => l ++ [u]

variable {α : Type} {e : α → Tree} {X U : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (U a)] {n b : α → ℕ} {x : ∀ a, X a}

@[ptime] theorem psample_randomIndex (hn : PTime e n) (small : PBound e fun a => 2 ^ n a) :
    PSample e fun a => randomIndex (n a) := by
  unfold randomIndex
  ptime

/-- Polynomially many randomized steps, in which the state stays short. -/
theorem psample_recurrence {μ : ∀ a, ℕ → Law (X a)} {f : ∀ a, Fin (n a) → X a → Law (X a)} (start : ∀ a, μ a 0 = .pure (x a))
    (succ : ∀ a (i : Fin (n a)), μ a (i + 1) = (μ a i).bind (f a i))
    (short : ∀ a, ∀ i ≤ n a, ∀ y ∈ (μ a i).support, codeLength y ≤ b a) (hx : PTime e x) (hn : PTime e n) (hb : PTime e b)
    (hf : PSample (ext e fun a => Fin (n a) × X a) fun p => f p.1 p.2.1 p.2.2) : PSample e fun a => μ a (n a) := by
  -- Work with the short states alone. A step that would leave them is not taken, and this never happens.
  let step a (i : Fin (n a)) (y : {y : X a // codeLength y ≤ b a}) : Law {y : X a // codeLength y ≤ b a} :=
    (f a i y.1).map fun y' => if h : codeLength y' ≤ b a then ⟨y', h⟩ else y
  have first a : codeLength (x a) ≤ b a := short a 0 (Nat.zero_le _) _ (by simp [start])
  have bounded : Bounded e fun a => {y : X a // codeLength y ≤ b a} :=
    ⟨b, hb.pbound, fun a y => (codeLength_eq y.1).ge.trans y.2⟩
  have same a : ∀ i ≤ n a, μ a i = (randomSteps (step a) ⟨x a, first a⟩ i).map (·.1) := fun i le => by
    induction i with
    | zero => exact start a
    | succ i ih =>
      have next : μ a (i + 1) = _ := (succ a ⟨i, le⟩).trans (congrArg (Law.bind · (f a ⟨i, le⟩)) (ih (by omega)))
      rw [next, randomSteps_succ _ _ ⟨i, le⟩]
      refine Law.bind_congr_support (randomSteps (step a) _ i) (f := fun y => f a ⟨i, le⟩ y.1)
        (g := fun y => (step a ⟨i, le⟩ y).map (·.1)) fun y hy => Law.ext' fun φ => Law.ex_congr_support _ fun y' hy' => ?_
      have stays := short a (i + 1) le y' (next ▸ Law.mem_support_bind.2 ⟨y.1, Law.mem_support_map.2 ⟨y, hy, rfl⟩, hy'⟩)
      simp [stays]
  have steps : PSample e fun a => randomSteps (step a) ⟨x a, first a⟩ (n a) :=
    .randomSteps bounded hn (.map (by ptime) (.dite (by ptime [PTime.codeLength]) PTree.self.snd (by ptime))) hx hn
  exact (steps.map (f := fun _ y => y.1) PTime.var.subtypeVal).congr fun a => same a _ le_rfl

@[ptime] theorem psample_chain {step : ∀ a, U a → X a → Law (X a)} {l : ∀ a, List (U a)} (hX : Bounded e X) (hx : PTime e x)
    (hl : PTime e l) (hstep : PSample (ext e fun a => U a × X a) fun p => step p.1 p.2.1 p.2.2) :
    PSample e fun a => chain (step a) (x a) (l a) := by
  obtain ⟨_, hb, short⟩ := hX
  obtain ⟨b, hb, le⟩ := hb.exists_ptime
  refine (psample_recurrence (μ := fun a i => chain (step a) (x a) ((l a).take i)) (n := fun a => (l a).length)
    (f := fun a i => step a (l a)[i.val]) (fun _ => rfl) (fun a i => ?_)
    (fun a _ _ y _ => (codeLength_eq y).trans_le ((short a y).trans (le a))) hx (by ptime) hb (by ptime)).congr (by simp)
  rw [← chain_concat, List.take_append_getElem]

/-- The members stay short because each could also have come from the samplable law `β`. -/
theorem psample_grow {next : ∀ a, List (U a) → Law (U a)} {β : ∀ a, Law (U a)} (hβ : PSample e β)
    (sub : ∀ a l, (next a l).support ⊆ (β a).support) (hn : PTime e n)
    (hnext : PSample (ext e fun a => List (U a)) fun p => next p.1 p.2) : PSample e fun a => grow (next a) (n a) := by
  obtain ⟨b, hb, short⟩ := exists_bound_on_support hβ (m := fun _ u => codeLength u) PTime.var.codeLength
  have size a (i : ℕ) : ∀ l ∈ (grow (next a) i).support, codeLength l ≤ i * (b a + 1) + 1 := by
    induction i with
    | zero => simpa [grow, codeLength_eq] using size_enc_list ([] : List (U a)) |>.le
    | succ i ih =>
      simp only [grow, Law.mem_support_bind, Law.mem_support_map]
      rintro _ ⟨l, hl, u, hu, rfl⟩
      have concat : codeLength (l ++ [u]) = codeLength l + (codeLength u + 1) := by
        simp [codeLength_eq, size_enc_list (β := U a)]
        omega
      linarith [ih l hl, short a u (sub a l hu)]
  exact psample_recurrence (μ := fun a => grow (next a)) (f := fun a _ l => (next a l).map fun u => l ++ [u])
    (b := fun a => n a * (b a + 1) + 1) (fun _ => rfl) (fun _ _ => rfl)
    (fun a i le l hl => (size a i l hl).trans (by gcongr)) .nil hn (by ptime) (by ptime)

end OTThreshold.Criterion
