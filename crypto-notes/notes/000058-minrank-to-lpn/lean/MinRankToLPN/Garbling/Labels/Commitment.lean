import MinRankToLPN.Garbling.Parts
import MinRankToLPN.Garbling.Labels.Generator

/-!
# The transcript and its labels

The transcript is a quadratic map with its value at the secret input `x`, and the bit `τ` is added to one bit of that value. The other
bits form a seed for each literal. The circuit recomputes the seed from `x`, but adds a uniform string to it if the literal is inactive.
A generator then stretches both versions of the seed, and the error of decryption is the sum of the two results.

The paper uses Naor's commitment, and makes `τ` one more input. Nothing needs the commitment to be binding, so we let the circuit
compute `τ` from `x`.
-/

noncomputable section
namespace MinRankToLPN.Labels
open Complexity Cryptography PlainMinRank Conditioning

variable {M n k d : ℕ} {𝒟 : Tests} {ε : ℝ}

/-- One bit that hides `τ`, and `n` bits for each literal. -/
abbrev Output (M n : ℕ) : Type := Option (Literal M × Fin n) → F2

/-- The two polynomials, computed from a transcript `p` without its opening. The coins `c` hold a generator and a string for each
literal. -/
def polynomials (c : Literal M → (Str n → Str k) × Str n) (p : (Str M → Output M n) × Output M n) :
    (Str M → Literal M → Str k) × (Str M → F2) :=
  (fun y ℓ => (c ℓ).1 (fun i => p.2 (some (ℓ, i))) + (c ℓ).1 fun i => p.1 y (some (ℓ, i)) + (y ℓ.1 + ℓ.2) * (c ℓ).2 i,
    fun y => p.1 y none + p.2 none)

variable (Q : Law (Str M → Output M n)) (G : Law (Str n → Str k))

/-- The two polynomials for the input `x` and the bit `τ`. The map `Q` makes the transcript, and copies of `G` stretch the seeds. -/
def commit (x : Str M) (τ : F2) : Law ((Str M → Literal M → Str k) × (Str M → F2)) :=
  ((G.prod (unif (Str n))).iid (Literal M)).bind fun c => Q.map fun f => polynomials c (f, f x + fun o => o.elim τ fun _ => 0)

variable {Q G}

/-- They have low degree. At `x` they give the bit, and no error for the active literals. -/
theorem commit_correct (hQ : ∀ f ∈ Q.support, DegLE f 2) (hG : ∀ g ∈ G.support, DegLE g d) (pos : 0 < d) {x τ Δ t}
    (h : (Δ, t) ∈ (commit Q G x τ).support) : DegLE Δ (d * 2) ∧ DegLE t (d * 2) ∧ t x = τ ∧ ∀ i, Δ x (i, x i) = 0 := by
  obtain ⟨c, hc, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨f, hf, eq⟩ := Law.mem_support_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have outer (ℓ : Literal M) := hG _ (Law.mem_support_prod.1 (Law.mem_support_pi.1 hc ℓ)).1
  have inner := degLE_pi.1 (hQ f hf)
  have seed (ℓ : Literal M) (i : Fin n) : DegLE (fun y : Str M => f y (some (ℓ, i)) + (y ℓ.1 + ℓ.2) * (c ℓ).2 i) 2 :=
    (inner _).add (DegLE.mul (d := 1) (e := 1) ((DegLE.apply ℓ.1).add (.const ℓ.2)) (.const _))
  exact ⟨degLE_pi.2 fun ℓ => .add (.const _) (degLE_subst (outer ℓ) (seed ℓ)), ((inner none).add (.const _)).mono (by omega),
    add_add_cancel_left (f x none) τ, fun i => by simp [ZModModule.add_self]⟩

/-- The commitment hides its bit: the polynomials look as if they came from a uniform transcript. -/
theorem commit_hides (hQ : IsGenerator (afterDegree d 𝒟) ε 2 Q) (hG : ∀ g ∈ G.support, DegLE g d) (pos : 0 < d) (τ : F2) :
    𝒟.Near ε ((unif _).bind fun x => commit Q G x τ)
      (((G.prod (unif (Str n))).iid (Literal M)).bind fun c => (Q.prod (unif _)).map (polynomials c)) := by
  let bit : Output M n := fun o => o.elim τ fun _ => 0
  have transcript : (afterDegree d 𝒟).Near ε ((unif _).bind fun x => Q.map fun f => (f, f x + bit)) (Q.prod (unif _)) :=
    (hQ.near.map (fun p => (p.1, p.2 + bit)) ((AffineIn.refl _).fst.pair ((AffineIn.refl _).snd.add (.const _)))).congr
      (Law.bind_comm Q (unif (Str M)) fun f x => .pure (f, f x + bit))
      (Q.bind_congr fun f => law_comp (law_add_right bit) fun y => (f, y))
  simp only [commit]
  rw [Law.bind_comm]
  refine .bind _ fun c hc => near_map_of_degLE transcript (f := polynomials c) ?_
  have outer (ℓ : Literal M) := hG _ (Law.mem_support_prod.1 (Law.mem_support_pi.1 hc ℓ)).1
  refine degLE_pair (degLE_pi.2 fun y => degLE_pi.2 fun ℓ => .mono ?_ (mul_one d).le)
    (degLE_pi.2 fun y => ((degLE_entry y none).add (degLE_output none)).mono pos)
  exact (degLE_subst (outer ℓ) fun i => degLE_output _).add (degLE_subst (outer ℓ) fun i => (degLE_entry y _).add (.const _))

/-- **Step 1 of Section 12.4.** The seeds of the inactive literals are uniform, so their stretched values hide anything. -/
theorem commit_masks (hG : IsGenerator 𝒟 ε d G)
    (linear : ∀ a : Literal M → Str n, (Q.map fun f y o => f y o + o.elim 0 fun p => (y p.1.1 + p.1.2) * a p.1 p.2) = Q)
    (x : Str M) (τ : F2) (m : Literal M → Str k) (active : ∀ i, m (i, x i) = 0) :
    𝒟.Near (Fintype.card (Literal M) * (ε + ε)) ((commit Q G x τ).map fun p => (fun y => p.1 y + m, p.2)) (commit Q G x τ) := by
  let stretched (f : Str M → Output M n) (ℓ : Literal M) :=
    (G.prod (unif (Str n))).map fun c => (c.1, c.1 fun i => f x (some (ℓ, i)) + (x ℓ.1 + ℓ.2) * c.2 i)
  let rest (f : Str M → Output M n) (z : Literal M → (Str n → Str k) × Str k) :=
    (fun y ℓ => (z ℓ).2 + (z ℓ).1 fun i => f y (some (ℓ, i)), fun y => f y none + (f x none + τ))
  -- The quadratic map absorbs the multiples of the uniform strings, which then occur only in the seeds.
  have moved : commit Q G x τ = Q.bind fun f => (Law.pi (stretched f)).map (rest f) := by
    simp only [stretched, Law.pi_map, Law.map_map]
    refine Eq.trans (Law.bind_congr _ fun c => ?_) (Law.bind_comm _ Q _)
    conv_lhs => rw [← linear fun ℓ => (c ℓ).2]
    exact Q.map_congr fun f => by simp [polynomials, rest, add_add_cancel_right]
  -- An active literal has nothing to hide, and an inactive one has a pseudorandom string to hide it with.
  have each (f : Str M → Output M n) (ℓ : Literal M) :
      𝒟.Near (ε + ε) ((stretched f ℓ).map fun p => (p.1, p.2 + m ℓ)) (stretched f ℓ) := by
    by_cases h : x ℓ.1 = ℓ.2
    · have zero : m ℓ = 0 := by simpa only [h] using active ℓ.1
      exact .of_eq (by linarith [hG.near.nonneg]) (by simp only [zero, add_zero]; rfl)
    have seed : stretched f ℓ = G.bind fun g => law fun s => (g, g s) := by
      simp only [stretched, F2.add_eq_one_iff.2 h, one_mul]
      exact G.bind_congr fun g => law_comp (law_add_left fun i => f x (some (ℓ, i))) fun s => (g, g s)
    rw [seed]
    exact ((hG.near.map _ ((AffineIn.refl _).fst.pair ((AffineIn.refl _).snd.add (.const (m ℓ))))).congr rfl
      (G.bind_congr fun g => law_comp (law_add_right (m ℓ)) fun y => (g, y))).trans hG.near.symm
  rw [moved, Law.bind_map]
  refine .bind Q fun f _ => ((Tests.Near.pi (each f)).map (rest f) (.pair (.pi fun y => .pi fun ℓ => ?_) (.const _))).congr ?_ rfl
  · exact (AffineIn.refl _).additive (fun z => (rest f z).1 y ℓ) fun _ _ => add_add_add_comm _ _ _ _
  · rw [Law.pi_map, Law.map_map, Law.map_map]
    exact Law.map_congr _ fun z => Prod.ext (funext fun y => funext fun ℓ => add_right_comm _ _ _) rfl

/-- The labels at one size. The hypothesis `linear` says that `Q` has uniform linear and constant terms. -/
theorem hasLabels_of_generators (hQ : IsGenerator (afterDegree d 𝒟) ε 2 Q) (hG : IsGenerator 𝒟 ε d G) (pos : 0 < d) (inputs : 0 < M)
    (linear : ∀ (i : _ → Fin M) (a c : Output M n), (Q.map fun f x j => f x j + (a j * x (i j) + c j)) = Q) {ε' : ℝ}
    (loss : (4 * M : ℕ) * ε ≤ ε') : HasLabels 𝒟 ε' (d * 2) M k := by
  have := mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 inputs : (1 : ℝ) ≤ M) hG.near.nonneg
  push_cast at loss
  refine ⟨commit Q G, fun _ _ _ _ => commit_correct hQ.degree hG.degree pos,
    fun x τ m active => (commit_masks hG (fun a => ?_) x τ m active).mono (by simp; linarith),
    ((commit_hides hQ hG.degree pos 0).trans (commit_hides hQ hG.degree pos 1).symm).mono (by linarith [hG.near.nonneg])⟩
  refine Eq.trans (Q.map_congr fun f => funext fun y => funext fun o => ?_)
    (linear (·.elim ⟨0, inputs⟩ (·.1.1)) (·.elim 0 fun p => a p.1 p.2) (·.elim 0 fun p => p.1.2 * a p.1 p.2))
  cases o <;> simp only [Option.elim] <;> ring

end MinRankToLPN.Labels
