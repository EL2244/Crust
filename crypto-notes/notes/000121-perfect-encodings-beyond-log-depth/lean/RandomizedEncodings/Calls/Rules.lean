import RandomizedEncodings.Calls.Kinds

/-! # Rules for encodings (Lemma 7.3) -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset
open scoped Pointwise

variable {Y ι κ β : Type} {A : Functionality Y ι} {A' : Functionality Y κ} {𝒞 𝒞' : Set (Call Y)}
  {n n' T T' D D' : ℕ} {ψ φ : Y → F2} {S S' : Set (Y → F2)}

/-- Copies of a functionality, indexed by `β`. -/
def copies (β : Type) (A : Functionality Y ι) : Functionality Y (β × ι) := {a | ∀ b, (fun y i => a y (b, i)) ∈ A}

namespace Encodes

theorem of_subset {A' : Functionality Y ι} (h : A ⊆ A') : Encodes A A' T D := rename (Equiv.refl ι) h

/-- Renaming the results of the functionality that is encoded. -/
theorem rename_left {μ : Type} {A'' : Functionality Y μ} (h : Encodes A' A'' T D) (e : κ ≃ ι)
    (he : ∀ a ∈ A, (fun y j => a y (e j)) ∈ A') : Encodes A A'' T D := by
  simpa using (rename (T := 0) (D := 0) e he).trans h

theorem copies (β : Type) [Finite β] [Finite ι] [Finite κ] (h : Encodes A A' T D) :
    Encodes (copies β A) (copies β A') T D :=
  ((concat fun _ : β => h).trans (rename (T := 0) (D := 0) (A' := RandomizedEncodings.copies β A')
    (Equiv.sigmaEquivProd β κ).symm fun _ ha => ha)).rename_left (Equiv.sigmaEquivProd β ι) fun _ ha => ha

/-- **Lemma 7.3 (d)**, padding: the further labels are fresh coins. -/
theorem pad [Finite ι] [Finite κ] (h : Nat.card ι ≤ Nat.card κ) : Encodes (key ι ψ) (key κ ψ) 0 0 := by
  have hcard : Nat.card κ = Nat.card (ι ⊕ Fin (Nat.card κ - Nat.card ι)) := by
    rw [Nat.card_sum, Nat.card_fin]; omega
  have longer : Encodes (key ι ψ) (key (ι ⊕ Fin (Nat.card κ - Nat.card ι)) ψ) 0 0 := by
    refine ⟨Fin (Nat.card κ - Nat.card ι), inferInstance, fun a r y => Sum.elim (a y) r, fun w i => w (.inl i),
      ⟨Nat.card_sum.symm, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ _ e => funext fun c => congrFun e (.inr c)⟩, ?_,
      fun _ => .coord _⟩
    · rintro a ha r (i | c)
      exacts [ha i, const_mem_lookup ψ (r c)]
    · rintro y (i | c)
      exacts [.argument y i, .coin c]
  obtain ⟨e⟩ := Finite.card_eq.1 hcard
  exact longer.trans (rename (T := 0) (D := 0) (A' := key κ ψ) e fun _ ha j => ha (e j))

/-- The table for an XOR gate: `α (ψ + φ) + β = (α ψ + μ) + (α φ + β + μ)`. -/
theorem xor : Encodes (key Unit fun y => ψ y + φ y) (calls fun b : Bool => label (bif b then ψ else φ)) 3 1 := by
  let s := fun y => ψ y + φ y
  refine ⟨Unit, inferInstance, fun a r y b => bif b then slope s (a · ()) * ψ y + r ()
      else slope s (a · ()) * φ y + (table s (a · ()) 0 + r ()), fun w _ => w true + w false,
    ⟨by simp, ?_, ?_, ?_⟩, ?_, fun _ => (HasDepth.coord (d := 0) true).add (.coord false)⟩
  · rintro a - r (_ | _) y y' h <;> simp only [cond] at h ⊢ <;> rw [h]
  · intro a ha r y
    funext ()
    rw [label_eq (ha ()) y]
    exact (by decide : ∀ α β μ u v : F2, α * u + μ + (α * v + (β + μ)) = α * (u + v) + β) _ _ _ _ _
  · exact fun a _ y r r' e => funext fun _ => add_left_cancel (congrFun e true)
  · have hα := HasDepth.slope s fun y => HasDepth.argument (ρ := Unit) (e := 0) y ()
    have hβ := HasDepth.table s (fun y => HasDepth.argument (ρ := Unit) (e := 1) y ()) 0
    rintro y (_ | _)
    exacts [(hα.mul (.const (φ y))).add (hβ.add (.coin ())), (hα.mul (.const (ψ y))).add (.coin ())]

theorem encodedBy (h : Encodes A A' T D) (h' : EncodedBy A' 𝒞 n T' D') : EncodedBy A 𝒞 n (T + T') (D + D') :=
  let ⟨μ, hμ, C, hn, hC, h'⟩ := h'
  ⟨μ, hμ, C, hn, hC, h.trans h'⟩

end Encodes

namespace EncodedBy

theorem mono (h : EncodedBy A 𝒞 n T D) (hn : n ≤ n') (hT : T ≤ T') (hD : D ≤ D') : EncodedBy A 𝒞 n' T' D' :=
  let ⟨μ, hμ, C, hcard, hC, h⟩ := h
  ⟨μ, hμ, C, hcard.trans hn, hC, h.mono hT hD⟩

theorem card_le (h : EncodedBy A 𝒞 n T D) : Nat.card ι ≤ n :=
  let ⟨_, _, _, hcard, _, h⟩ := h
  h.card_le.trans hcard

theorem refl [Finite ι] {C : ι → Call Y} (h : ∀ i, C i ∈ 𝒞) : EncodedBy (calls C) 𝒞 (Nat.card ι) T D :=
  ⟨ι, inferInstance, C, le_rfl, h, .of_subset subset_rfl⟩

/-- Each call may be replaced by one that gives the encoder more choices. -/
theorem weaken (h : EncodedBy A 𝒞 n T D) (h𝒞 : ∀ C ∈ 𝒞, ∃ C' ∈ 𝒞', C ⊆ C') : EncodedBy A 𝒞' n T D := by
  obtain ⟨μ, hμ, C, hn, hC, h⟩ := h
  choose C' hC' hsub using fun j => h𝒞 _ (hC j)
  exact ⟨μ, hμ, C', hn, hC', h.trans (.of_subset (T := 0) (D := 0) fun _ ha j => hsub j (ha j))⟩

theorem of_subset (h : EncodedBy A 𝒞 n T D) (h𝒞 : 𝒞 ⊆ 𝒞') : EncodedBy A 𝒞' n T D :=
  h.weaken fun C hC => ⟨C, h𝒞 hC, subset_rfl⟩

theorem rename (h : EncodedBy A' 𝒞 n T D) (e : κ ≃ ι) (he : ∀ a ∈ A, (fun y j => a y (e j)) ∈ A') :
    EncodedBy A 𝒞 n T D := by
  simpa using (Encodes.rename (T := 0) (D := 0) e he).encodedBy h

theorem concat [Fintype β] {ι : β → Type} [∀ b, Finite (ι b)] {A : ∀ b, Functionality Y (ι b)} {n : β → ℕ}
    (h : ∀ b, EncodedBy (A b) 𝒞 (n b) T D) : EncodedBy (sideBySide A) 𝒞 (∑ b, n b) T D := by
  choose κ _ C hn hC h using h
  refine ⟨Σ b, κ b, inferInstance, fun j => C j.1 j.2, ?_, fun j => hC j.1 j.2,
    (Encodes.concat h).trans (.of_subset (T := 0) (D := 0) ?_)⟩
  · rw [Nat.card_sigma]
    exact sum_le_sum fun b _ => hn b
  · exact fun _ ha j => ha j.1 j.2

theorem copies (β : Type) [Finite β] [Finite ι] (h : EncodedBy A 𝒞 n T D) :
    EncodedBy (copies β A) 𝒞 (Nat.card β * n) T D := by
  have := Fintype.ofFinite β
  simpa using (concat fun _ : β => h).rename (A := RandomizedEncodings.copies β A) (Equiv.sigmaEquivProd β ι)
    fun _ ha => ha

/-- Encoding the two parts of a functionality separately. -/
theorem append [Finite ι] [Finite κ] {B : Functionality Y (ι ⊕ κ)} (h : EncodedBy A 𝒞 n T D)
    (h' : EncodedBy A' 𝒞 n' T D) (hB : ∀ a ∈ B, (fun y i => a y (.inl i)) ∈ A ∧ (fun y j => a y (.inr j)) ∈ A') :
    EncodedBy B 𝒞 (n + n') T D := by
  have finite (b : Bool) : Finite (bif b then κ else ι) := by cases b <;> assumption
  have both := concat (ι := fun b => bif b then κ else ι) (A := fun | false => A | true => A')
    (n := fun b => bif b then n' else n) (𝒞 := 𝒞) (T := T) (D := D) fun | false => h | true => h'
  simpa [add_comm] using both.rename (A := B) (Equiv.sumEquivSigmaBool ι κ).symm fun a ha =>
    fun | false => (hB a ha).1 | true => (hB a ha).2

/-- Encoding each call of a list separately. -/
theorem each [Finite ι] {C : ι → Call Y} (h : ∀ i, EncodedBy (calls fun _ : Unit => C i) 𝒞 n T D) :
    EncodedBy (calls C) 𝒞 (Nat.card ι * n) T D := by
  have := Fintype.ofFinite ι
  simpa using (concat h).rename (A := calls C) (Equiv.sigmaPUnit ι) fun _ ha i _ => ha i

/-- Encoding each call of an encoding in turn. -/
theorem bind (h : EncodedBy A 𝒞 n T D) (h' : ∀ C ∈ 𝒞, EncodedBy (calls fun _ : Unit => C) 𝒞' n' T' D') :
    EncodedBy A 𝒞' (n * n') (T + T') (D + D') := by
  obtain ⟨μ, _, C, hn, hC, h⟩ := h
  exact (h.encodedBy (each fun j => h' _ (hC j))).mono (Nat.mul_le_mul_right _ hn) le_rfl le_rfl

/-- **Lemma 7.3 (d).** An encoding of a key gives one of any shorter key. -/
theorem shorten [Finite ι] [Finite κ] (h : EncodedBy (key κ ψ) 𝒞 n T D) (hι : Nat.card ι ≤ Nat.card κ) :
    EncodedBy (key ι ψ) 𝒞 n T D := by
  simpa using (Encodes.pad hι).encodedBy h

/-- **Lemma 7.3 (e).** A label of a sum has an encoding by one label of each term. -/
theorem sum (hS : S.Nonempty) {k : ℕ} (h : ψ ∈ sumsOf (2 ^ k) S) :
    EncodedBy (key Unit ψ) (labelsOf S) (2 ^ k) (3 * k) k := by
  induction k generalizing ψ with
  | zero =>
    refine ((refl (𝒞 := {label ψ}) fun _ : Unit => rfl).weaken ?_).mono (by simp) le_rfl le_rfl
    rintro _ rfl
    obtain rfl | hψ : ψ = 0 ∨ ψ ∈ S := by simpa [one_nsmul] using h
    exacts [⟨_, ⟨_, hS.some_mem, rfl⟩, fun _ hf _ _ _ => hf rfl⟩, ⟨_, ⟨ψ, hψ, rfl⟩, subset_rfl⟩]
  | succ k ih =>
    rw [Nat.two_pow_succ, sumsOf, add_nsmul] at h
    obtain ⟨ψ, hψ, φ, hφ, rfl⟩ := h
    exact ((Encodes.xor (ψ := ψ) (φ := φ)).encodedBy (each (Bool.rec (ih hφ) (ih hψ)))).mono
      (by simp [pow_succ, mul_comm]) (by omega) (by omega)

/-- Splitting every label of an encoding into labels of its terms. -/
theorem split (hS : S.Nonempty) {k : ℕ} (h : EncodedBy A (labelsOf (sumsOf (2 ^ k) S)) n T D) :
    EncodedBy A (labelsOf S) (n * 2 ^ k) (T + 3 * k) (D + k) :=
  h.bind <| by rintro _ ⟨ψ, hψ, rfl⟩; exact sum hS hψ

end EncodedBy

theorem labelsOf_mono (h : S ⊆ S') : labelsOf S ⊆ labelsOf S' := Set.image_mono h

theorem Link.mono {ϰ ϰ' ρ ρ' : ℕ} (h : Link ϰ ρ ψ S) (hϰ : ϰ ≤ ϰ') (hρ : ρ ≤ ρ') (hS : S ⊆ S') : Link ϰ' ρ' ψ S' :=
  let ⟨B, hB, hB', h⟩ := h
  ⟨B, hB, hB'.trans (Nat.pow_le_pow_right two_pos hϰ),
    (h.of_subset (labelsOf_mono hS)).mono (Nat.mul_le_mul_right _ hρ) hϰ hϰ⟩

/-- There is a trivial link from `ψ` to any predicate that determines it. -/
theorem Link.of_label {ϰ ρ : ℕ} (hρ : 1 ≤ ρ) (hφ : φ ∈ S) (h : ψ ∈ label φ) : Link ϰ ρ ψ S := by
  refine ⟨1, le_rfl, Nat.one_le_two_pow,
    ((EncodedBy.refl (𝒞 := {label ψ}) fun _ : Fin 1 => rfl).weaken ?_).mono (by simpa using hρ) le_rfl le_rfl⟩
  rintro _ rfl
  exact ⟨_, ⟨φ, hφ, rfl⟩, fun _ hf _ _ e => hf (h e)⟩

end RandomizedEncodings
