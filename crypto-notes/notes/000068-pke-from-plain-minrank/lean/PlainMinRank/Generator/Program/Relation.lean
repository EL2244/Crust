import PlainMinRank.Generator.Program.Rounds

/-!
# From the rounds to the relation (Lemma 23.5(b) and Section 23.4)

The output of the generator is taken as the secret of a pad, and the rounds compute the codeword from the public families of that
pad. The data at the end is published under the pad. The first round runs the program for the operator of the *last* round, so the
same secret combination decodes the final data and selects the codeword that it cancels.
-/

noncomputable section
namespace PlainMinRank.Program
open Complexity Matrix Tests
-- What is published has seven indices, which is more than the search for instances allows by default.
set_option synthInstance.maxSize 1000

variable {𝒟 : Tests} {ε : ℝ} {k Q K θ θ₀ : ℕ}

/-- A sequence of masked values is pseudorandom if each value depends on the later masks only through their public parts. -/
theorem masked_sequence {ι Ω A V : Type} [Fintype ι] [AddCommGroup A] [AddCommGroup V] [Finite V] (time : ι → ℕ) {μ : ι → Law Ω}
    {O : Ω → A} {T : Ω → V} (h : ∀ i, 𝒟.Pseudorandom ε (μ i) O T) (F : (ι → A) → (ι → Ω) → ι → V)
    (hF : ∀ w, Affine fun o => F o w) (past : ∀ o w w' i, (∀ j, time j < time i → w j = w' j) → F o w i = F o w' i) :
    𝒟.Pseudorandom (Fintype.card ι * ε) (Law.pi μ) (fun _ => (0 : F2)) fun w i => F (fun j => O (w j)) w i + T (w i) := by
  classical
  refine .chain (fun i => Finset.univ.sup time - time i) fun i => .fix_others i fun w _ => ?_
  refine (h i).link
    (fun ω j => F (fun j => O (Function.update w i ω j)) (Function.update w i ω) j + T (Function.update w i ω j))
    (fun i => Finset.univ.sup time - time i) i
    (fun ω => F (fun j => if j = i then O ω else O (w j)) w + fun j => if j = i then 0 else T (w j)) (fun ω j le => ?_)
    (((hF w).through _ (by affine)).add (.const _)) (.const 0)
  have := Finset.le_sup (f := time) (Finset.mem_univ j)
  rw [past _ _ w j fun j' lt => Function.update_of_ne (by rintro rfl; omega) _ _]
  by_cases e : j = i <;> simp [e, Function.update_apply, apply_ite O, add_comm]

/-- **Step 4.** Let a pseudorandom `list` be computed from the public parts of a pad and of a generator, with the coins `w`. Then
the pad, with the output `s` of the generator as its secret, hides any further function `last` of those coins. -/
theorem masks_and_pad {Ω₀ Ω M A B V : Type} [AddCommGroup A] [AddCommGroup B] [Finite B] [AddCommGroup V] [Module F2 V] [Finite V]
    {μ₀ : Law Ω₀} {μ : Law Ω} {ν : Law M} {Γ : Ω₀ → Fin K → V} {s₀ : Ω₀ → Fin K → F2} {E : Ω₀ → V} {W : Ω → A}
    {s : Ω → Fin K → F2} {ε' : ℝ} (pad : 𝒟.Pseudorandom ε μ₀ Γ fun ω => codeword (Γ ω) (s₀ ω) + E ω)
    (generator : 𝒟.Pseudorandom ε μ W s) (list : (Fin K → V) → A → M → B) (last : M → V)
    (hidden : ∀ Γ W, 𝒟.Pseudorandom ε' ν (fun _ => (0 : F2)) (list Γ W)) (left : ∀ W w, Affine fun Γ => list Γ W w)
    (right : ∀ Γ w, Affine fun W => list Γ W w) :
    𝒟.PseudorandomIn (ε + ε + ε')
      {T | ∃ ω₀ ω, ∃ w ∈ ν.support, (list (Γ ω₀) (W ω) w, last w + codeword (Γ ω₀) (s ω) + E ω₀) = T} := by
  have first : 𝒟.Pseudorandom ε' ((μ₀.prod μ).prod ν) (fun _ => (0 : F2)) fun p => list (Γ p.1.1) (W p.1.2) p.2 :=
    .fix_left fun ω _ => hidden (Γ ω.1) (W ω.2)
  have fresh := uniform_secret (fun ω₀ => codeword (Γ ω₀)) s₀ E pad fun _ => codeword_add _
  have second : 𝒟.Pseudorandom (ε + ε) ((μ₀.prod μ).prod ν) (fun p => ((0 : F2), list (Γ p.1.1) (W p.1.2) p.2))
      fun p => last p.2 + codeword (Γ p.1.1) (s p.1.2) + E p.1.1 :=
    .fix_right fun w _ => Pseudorandom.subst (σ := Γ) (fun ω₀ s => last w + codeword (Γ ω₀) s + E ω₀)
      (fun ω₀ ω => ((0 : F2), list (Γ ω₀) (W ω) w)) (fresh.add (fun _ => last w) fun _ => add_rotate _ _ _) generator (by affine)
      (fun ω => .pair (.const _) ((AffineIn.refl Γ).map (left (W ω) w)))
      fun ω₀ => .pair (.const _) ((AffineIn.refl W).map (right (Γ ω₀) w))
  refine ⟨_, (first.pair second).near_unif, fun T hT => ?_⟩
  obtain ⟨⟨⟨ω₀, ω⟩, w⟩, hw, eq⟩ := Law.mem_support_map.1 hT
  exact ⟨ω₀, ω, w, (Law.mem_support_prod.1 hw).2, eq⟩

/-- The steps of `Q + 1` rounds. -/
abbrev Step (Q k : ℕ) := Fin (Q + 1) × Fin (steps k)

/-- Step `s` of round `i`. Rounds are counted cyclically, so round `i + Q` is the one before round `i`. -/
def stepAt [NeZero (steps k)] (i s : ℕ) : Step Q k := (Fin.ofNat _ i, Fin.ofNat _ s)

theorem stepAt_eq [NeZero (steps k)] {i s : ℕ} (hi : i < Q + 1) (hs : s < steps k) :
    (stepAt i s : Step Q k) = (⟨i, hi⟩, ⟨s, hs⟩) :=
  Prod.ext (Fin.ext (Nat.mod_eq_of_lt hi)) (Fin.ext (Nat.mod_eq_of_lt hs))

theorem stepAt_around [NeZero (steps k)] (i s : ℕ) : (stepAt (i + 1 + Q) s : Step Q k) = stepAt i s :=
  Prod.ext (Fin.ext ((congrArg (· % (Q + 1)) (by omega)).trans (Nat.add_mod_right i (Q + 1)))) rfl

/-- All published families as one list. The family `none` is the one that the relation is solved for. -/
def asList {A B C D R J V : Type} [AddCommGroup V] :
    (A → B → C → D → J → V) × (Option R × J → V) →+ (Option (R ⊕ A × B × C × D) → J → V) :=
  .mk' (fun T i => Option.elim i (fun j => T.2 (none, j))
    (Sum.elim (fun r j => T.2 (some r, j)) fun c => T.1 c.1 c.2.1 c.2.2.1 c.2.2.2))
    fun _ _ => by funext i; rcases i with _ | _ | _ <;> rfl

theorem asList_onto {A B C D R J V : Type} [AddCommGroup V] : Function.Surjective (@asList A B C D R J V _) := fun U =>
  ⟨(fun a b c d => U (some (.inr (a, b, c, d))), fun c => U (c.1.map .inl) c.2), by funext i; rcases i with _ | _ | _ <;> rfl⟩

/-- A generator with `K` bits of output, in the form in which the rounds use it. Its `Q` matrices `W` read the symbols of the seed
`x`, among the first `m`, in the order `read`. The output is a linear function of one row of their product. -/
def HasGenerator (𝒟 : Tests) (ε : ℝ) (Y N : Type) [Fintype N] [DecidableEq N] (m Q K : ℕ) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (W : Ω → ℕ → Y → Matrix N N F2) (x : Ω → ℕ → Y) (read : ℕ → ℕ) (row : N → F2)
    (out : Matrix N (Fin K) F2), (∀ i, read i < m) ∧
    𝒟.Pseudorandom ε μ W fun ω => row ᵥ* product (fun i => W ω i (x ω (read i))) Q ᵥ* out

variable {Y Z J P R S N ι : Type}

/-- The data before the first round: the public families `Γ` of the pad, at the places that the output is taken from. -/
def firstData (out : Matrix N (Fin K) F2) (Γ : Fin K → Option R × J → Matrix P P F2) (r : Option R) (n : N) : Tuple Z J P :=
  fun _ j => codeword Γ (out n) (r, j)

theorem affine_firstData (out : Matrix N (Fin K) F2) : Affine (firstData (Z := Z) (J := J) (P := P) (R := R) out) :=
  (AffineIn.refl _).additive _ fun _ _ => by unfold firstData; simp only [codeword_add_left]; rfl

namespace MergeProgram
variable [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype R] [Fintype S] [Fintype N] [DecidableEq N] [Fintype ι]
  {𝒜 : Subalgebra F2 (Matrix P P F2)} {tower : ℕ → Subalgebra F2 (Matrix P P F2)} (G : MergeProgram 𝒜 Z R S k)

section
variable [NeZero (steps k)] (read : ℕ → ℕ)

/-! ## What is published -/

/-- The result of the step `c` for the symbol `y`. The masks are `w`, and their public operators are `o`. -/
def result (D : Option R → N → Tuple Z J P) (W : ℕ → Y → Matrix N N F2) (o : Step Q k → Y → Operator Z P)
    (w : Step Q k → Mask Y (S × N) Z J P) (c : Step Q k) (y : Y) : S × N → Tuple Z J P :=
  G.advance (read c.1) c.2 (o (stepAt (c.1 + Q) c.2) y) (W c.1 y)
    (G.current (G.data D (fun i s => w (stepAt i s)) c.1) (fun s => w (stepAt c.1 s)) c.2)

/-- Each step publishes its results under its mask. -/
def published (D : Option R → N → Tuple Z J P) (W : ℕ → Y → Matrix N N F2) (w : Step Q k → Mask Y (S × N) Z J P) (c : Step Q k) :
    Y → S × N → Tuple Z J P := G.result read D W (fun c => (w c).O) w c + (w c).value

/-- The data after the last round, which is published under the pad. -/
def lastData (row : N → F2) (e : Bool × Z) (w : Step Q k → Mask Y (S × N) Z J P) (c : Option R × J) : Matrix P P F2 :=
  codeword (G.unload (w (stepAt Q (steps k - 1))).X c.1) row e c.2

/-! ## It looks uniform -/

theorem affine_published_data (W : ℕ → Y → Matrix N N F2) (w : Step Q k → Mask Y (S × N) Z J P) :
    Affine fun D => G.published read D W w := by
  have arrays (w : ℕ → ℕ → Mask Y (S × N) Z J P) : ∀ i s, Affine fun D => G.current (G.data D w i) (w i) s
    | 0, 0 => (AffineIn.refl _).additive G.load fun _ _ => funext fun _ => codeword_add_left _ _ _
    | _ + 1, 0 => .const (G.load (G.unload _))
    | _, _ + 1 => .const (Mask.X _)
  exact .pi fun c => .add (.pi fun y => (arrays (fun i s => w (stepAt i s)) c.1 c.2).map (affine_mix _ _)) (.const _)

theorem affine_published_program (D : Option R → N → Tuple Z J P) (w : Step Q k → Mask Y (S × N) Z J P) :
    Affine fun W => G.published read D W w := by
  have matrices (i s : ℕ) (y : Y) : Affine fun W : ℕ → Y → Matrix N N F2 => if s = read i then W i y else 1 := by affine
  exact .pi fun c => .add (.pi fun y => (matrices c.1 c.2 y).map (affine_mix_second _ _)) (.const _)

/-- **Lemma 23.5(b).** The masks hide all results, although each result is computed from the secret part of the mask before. -/
theorem published_pseudorandom [Fintype Y] [Fintype J] {ν : Step Q k → Law (Mask Y (S × N) Z J P)}
    (masks : ∀ c, 𝒟.Pseudorandom ε (ν c) (fun m => m.O) fun m => m.value) (D : Option R → N → Tuple Z J P)
    (W : ℕ → Y → Matrix N N F2) :
    𝒟.Pseudorandom (Fintype.card (Step Q k) * ε) (Law.pi ν) (fun _ => (0 : F2)) (G.published read D W) := by
  have operators (c : Step Q k) (y : Y) : Affine fun o : Step Q k → Y → Operator Z P => o c y := by affine
  refine masked_sequence (fun c => c.1 * steps k + c.2) masks (G.result read D W)
    (fun w => .pi fun c => .pi fun y => ((operators _ y).map (G.affine_layer c.2)).map (affine_mix_first _ _)) ?_
  rintro o w w' ⟨⟨i, hi⟩, _ | s, hs⟩ same <;> funext y <;> simp only [result, current]
  · rcases i with _ | i
    · rfl
    · simp only [data, same (stepAt i (steps k - 1)) (by rw [stepAt_eq (by omega) (by omega)]; simp only [Nat.succ_mul]; omega)]
  · rw [same (stepAt i s) (by simp [stepAt_eq hi (Nat.lt_of_succ_lt hs)])]

/-! ## It satisfies a relation (Step 3) -/

/-- Decoded with the operator of the last round, the final data and the codeword of the pad agree, up to noise and the families
that the steps have published. -/
theorem lastData_cancels (mono : Monotone tower) (below : ∀ i, tower i ≤ 𝒜) (lt : ∀ i, read i < steps k)
    {T : ι → J → Matrix P P F2} {w : Step Q k → Mask Y (S × N) Z J P}
    (fits : ∀ c, (w c).Fits (tower (order k c.2)) (tower (order k c.2 + 1)) θ) {out : Matrix N (Fin K) F2}
    {Γ : Fin K → Option R × J → Matrix P P F2} {W : ℕ → Y → Matrix N N F2}
    (known : ∀ c y a e, G.published read (firstData out Γ) W w c y a e ∈ code T) (x : ℕ → Y) (row : N → F2) (e : Bool × Z) :
    ∃ φ : Option R → F2, φ none = 1 ∧ Explained 𝒜 T ((Q + 1) * ((3 * Fintype.card (Bool × Z)) ^ (k + 1) * θ))
      (codeword (fun r j => G.lastData row e w (r, j)) φ +
        codeword (fun r j => codeword Γ (row ᵥ* product (fun i => W i (x (read i))) (Q + 1) ᵥ* out) (r, j)) φ) := by
  let O (i s : ℕ) := (w (stepAt (i + Q) s)).O (x s)
  have valid (c : Step Q k) (y : Y) (e e') : (w c).O y e e' ∈ 𝒜 := below _ ((fits c).mem y e e')
  have all := G.rounds (T := T) (θ := θ) mono below O (firstData out Γ) (fun i s => w (stepAt i s)) x
    (fun i => W i (x (read i))) lt (fun i => by simp only [O, stepAt_around]) (fun _ _ => valid _ _)
    (fun i s hs => by simpa only [stepAt, Fin.val_ofNat, Nat.mod_eq_of_lt hs] using fits (stepAt i s)) (Q + 1)
    (fun i hi s hs a e => by
      have same : (if s = read i then W i (x (read i)) else 1) = if s = read i then W i (x s) else 1 :=
        if_ctx_congr Iff.rfl (fun h => by rw [h]) fun _ => rfl
      simp only [advance, same, stepAt_eq hi hs]
      exact known (⟨i, hi⟩, ⟨s, hs⟩) (x s) a e) row e
  rw [show O (Q + 1) = O 0 by simp only [O, stepAt_around, zero_add]] at all
  refine ⟨fun r => G.state (O 0) 0 ⬝ᵥ G.start r, (G.value _ fun _ => valid _ _).1, all.congr ?_⟩
  have output (u : N → F2) (r : Option R) : codeword (firstData out Γ r) u e = fun j => codeword Γ (u ᵥ* out) (r, j) :=
    funext fun j => by rw [codeword_vecMul]; simp only [codeword_apply, firstData]
  rw [decode, decode, codeword_apply _ _ e, codeword_apply _ _ e]
  simp only [output]
  rfl

/-- So among all published families, one is explained by the others. -/
theorem explained_published [Fintype Y] (mono : Monotone tower) (below : ∀ i, tower i ≤ 𝒜)
    (lt : ∀ i, read i < steps k) {w : Step Q k → Mask Y (S × N) Z J P}
    (fits : ∀ c, (w c).Fits (tower (order k c.2)) (tower (order k c.2 + 1)) θ) (out : Matrix N (Fin K) F2)
    (Γ : Fin K → Option R × J → Matrix P P F2) (W : ℕ → Y → Matrix N N F2) (x : ℕ → Y) (row : N → F2) (e : Bool × Z)
    {E : Option R × J → Matrix P P F2} (small : E ∈ compression θ₀ θ₀)
    {U : Option (R ⊕ Step Q k × Y × (S × N) × Bool × Z) → J → Matrix P P F2}
    (eq : asList (G.published read (firstData out Γ) W w,
      G.lastData row e w + codeword Γ (row ᵥ* product (fun i => W i (x (read i))) (Q + 1) ᵥ* out) + E) = U) :
    Explained 𝒜 (fun i => U (some i)) ((Q + 1) * ((3 * Fintype.card (Bool × Z)) ^ (k + 1) * θ) + θ₀) (U none) := by
  have listed (i) : U (some i) ∈ code fun i => U (some i) := self_mem_code (fun i => U (some i)) i
  have known (c y a e) : G.published read (firstData out Γ) W w c y a e = U (some (.inr (c, y, a, e))) := by rw [← eq]; rfl
  obtain ⟨φ, one, cancels⟩ := G.lastData_cancels (T := fun i => U (some i)) (out := out) (Γ := Γ) (W := W) read mono below lt
    fits (fun c y a e => by rw [known]; exact listed _) x row e
  refine .of_combination (F := fun r => U (r.map .inl)) one (fun r => listed (.inl r))
    ((cancels.add (.of_noise (combine_mem_compression small φ))).congr ?_)
  rw [← codeword_add_left, ← codeword_add_left, ← eq]
  exact congrArg (codeword · φ) (funext fun r => by cases r <;> rfl)

end

include G in
/-- **Proposition 23.2, apart from the choice of parameters.** The published families look uniform, and one of them is explained
by the others. -/
theorem relation [Fintype Y] [Fintype J] [Nonempty Z] (mono : Monotone tower) (below : ∀ i, tower i ≤ 𝒜)
    (masks : ∀ i ≤ k - 1, HasMask 𝒟 ε Y (S × N) Z J (tower i) (tower (i + 1)) θ)
    (pad : 𝒟.Pad (V := Option R × J → Matrix P P F2) ε K (compression θ₀ θ₀))
    (generator : HasGenerator 𝒟 ε Y N (steps k) (Q + 1) K) :
    𝒟.PseudorandomIn (ε + ε + Fintype.card (Step Q k) * ε)
      {U : Option (R ⊕ Step Q k × Y × (S × N) × Bool × Z) → J → Matrix P P F2 |
        Explained 𝒜 (fun i => U (some i)) ((Q + 1) * ((3 * Fintype.card (Bool × Z)) ^ (k + 1) * θ) + θ₀) (U none)} := by
  obtain ⟨Ω₀, μ₀, Γ, s₀, E, small, pad⟩ := pad
  obtain ⟨Ω, μ, W, x, read, row, out, lt, generator⟩ := generator
  choose ν fits masks using fun c : Step Q k => masks _ (order_le k c.2)
  have : NeZero (steps k) := ⟨(Nat.zero_lt_of_lt (lt 0)).ne'⟩
  have e : Bool × Z := Classical.ofNonempty
  have hidden := masks_and_pad pad generator (fun Γ W w => G.published read (firstData out Γ) W w) (G.lastData row e)
    (fun Γ W => G.published_pseudorandom read masks _ W)
    (fun W w => (affine_firstData out).map (G.affine_published_data read W w)) fun Γ w => G.affine_published_program read _ w
  refine Mimics.image hidden asList asList_onto ?_
  rintro _ ⟨ω₀, ω, w, hw, rfl⟩
  exact G.explained_published read mono below lt (fun c => fits c _ (Law.mem_support_pi.1 hw c)) out (Γ ω₀) (W ω) (x ω) row e
    (small ω₀) rfl

end MergeProgram
end PlainMinRank.Program
