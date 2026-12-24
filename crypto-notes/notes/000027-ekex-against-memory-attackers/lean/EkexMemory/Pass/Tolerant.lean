import EkexMemory.Pass.Sample
import EkexMemory.Pass.Decode
import EkexMemory.Fingerprint.Codes
import EKEX.Quantum.Rules
import EKEX.Cost

/-! # The tolerant pass

Look for the images of a random sample of the coordinates, and decode. Unlike the pass of eKEX, this one does not mind if a few per cent
of the coordinates cannot be told from others. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX Geometry Finset
open Equiv (Perm)
open Fin (castLE castLEEmb)
open Classical
variable {G : GateSet} {p N c S : ℕ} [Modulus p] (le : c ≤ N) (few : S ≤ c)

/-- The marked coordinates stay in place, and those in the sample go where the searches say. -/
def guesses (found : Perm (Fin c) × (Fin S → Option (Fin c))) (o j : Fin N) : Prop :=
  (¬o < c ∧ o = j) ∨ ∃ k, castLE le (found.1 (castLE few k)) = o ∧ (found.2 k).map (castLE le) = some j

/-- The pass on the codes `Y` and `Y'`, given the search for the image of each coordinate. -/
def tolerantPass (Y Y' : Code p (Fin N)) (search : Fin c → Law (Option (Fin c))) : Law (Fin c → Fin c → Prop) :=
  (sample (castLEEmb few) search).map fun found i j => Decoded Y Y' (guesses le few found) (castLE le i) (castLE le j)

theorem hasCirc_carry (short : N ≤ 2 ^ 14) : HasCirc (fun guess : Fin N → Fin N → Prop => carry (p := p) guess) (2 ^ 40) := by circuit [carry]

theorem hasCirc_carried (short : N ≤ 2 ^ 14) :
    HasCirc (fun x : Code p (Fin N) × Code p (Fin N) × (Fin N → Fin N → Prop) => carried x.1 x.2.1 x.2.2) (2 ^ 68) := by
  have meet : HasCirc (fun x : Code p (Fin N) × Code p (Fin N) => x.1 ⊓ x.2) (2 ^ 62) := by circuit
  have kernel : HasCirc (fun M : Matrix (Fin N) (Fin N) (ZMod p) => LinearCode.ofParityCheck M) (2 ^ 62) := by circuit
  have moves := hasCirc_carry (p := p) short
  circuit [carried]

theorem hasCirc_decoded (short : N ≤ 2 ^ 14) :
    HasCirc (fun x : Code p (Fin N) × Code p (Fin N) × (Fin N → Fin N → Prop) => Decoded x.1 x.2.1 x.2.2) (2 ^ 80) := by
  have moves := hasCirc_carry (p := p) short
  have checks := hasCirc_carried (p := p) short
  have pinned : HasCirc (fun x : Code p (Fin N) × Code p (Fin N) × (Fin N → Fin N → Prop) => Pinned x.1 x.2.1 x.2.2) (2 ^ 70) := by
    unfold Pinned; circuit
  unfold Decoded; circuit [columns]

theorem quantum_tolerantPass {search : LongHash → (Code p (Fin N) × Code p (Fin N)) × Fin c → Law (Option (Fin c))} {T : ℝ}
    (runs : Quantum G search T) (short : N ≤ 2 ^ 14) :
    Quantum G (fun H x => tolerantPass le few x.1 x.2 fun o => search H (x, o)) (S * (T + 2 ^ 114) + 2 ^ 115) := by
  have decoded := hasCirc_decoded (p := p) short
  have guessed : HasCirc (fun found => guesses le few found) (2 ^ 70) := by unfold guesses; circuit
  have order : Quantum G (fun _ (_ : Code p (Fin N) × Code p (Fin N)) => unif (Perm (Fin c))) _ :=
    Samples.quantum (s := 2 ^ 100) (by circuit) (by circuit)
  have searches := Quantum.pi fun k : Fin S => runs.call (s := 2 ^ 100)
    (before := fun z : (Code p (Fin N) × Code p (Fin N)) × Perm (Fin c) => (z.1, z.2 (castLE few k))) (after := fun z => z.2) (by circuit) (by circuit) (by circuit)
  have rest := searches.call (s := 2 ^ 100) (before := fun z => z)
    (after := fun z (i j : Fin c) => Decoded z.1.1.1 z.1.1.2 (guesses le few (z.1.2, z.2)) (castLE le i) (castLE le j)) (by circuit) (by circuit) (by circuit)
  refine ((order.bind rest).mono ?_).congr fun H x => rfl
  rw [Fintype.card_fin]; push_cast; linarith

/-- The marked coordinates together with those in `B`. -/
def withMarked (B : Finset (Fin c)) : Finset (Fin N) := (Bᶜ.map (castLEEmb le))ᶜ

theorem mem_withMarked {B : Finset (Fin c)} {i : Fin N} : i ∈ withMarked le B ↔ ∀ o, castLE le o = i → o ∈ B := by
  simp only [withMarked, mem_compl, mem_map, not_exists, not_and', not_not, Fin.castLEEmb_apply]

theorem card_withMarked (B : Finset (Fin c)) : #(withMarked le B) = N - c + #B := by
  have := B.card_le_univ
  simp only [withMarked, card_compl, card_map, Fintype.card_fin] at this ⊢
  omega

/-- **The pass succeeds** at a code with few ambiguous coordinates, a large dual distance, and a large distance on most samples. -/
theorem tolerantPass_fails_le {Y : Code p (Fin N)} {g : Perm (Fin c)} {search : Fin c → Law (Option (Fin c))} {Ambiguous : Fin c → Prop}
    {S₀ E₀ E₁ : ℕ} {x miss wrong K : ℚ} [NeZero c] (range : E₀ + 2 ≤ S₀ ∧ 1 ≤ E₁ ∧ 2 * E₁ ≤ N) (wrong0 : 0 ≤ (wrong : ℝ))
    (rare : (unif (Fin c)).pr Ambiguous ≤ x) (checks : FewZeros Y.dual univ (N - 2 * E₁))
    (fine : ∀ B : Finset (Fin c), #B = S₀ →
      ((unif (Perm (Fin c))).pr fun σ => ¬FewZeros Y (withMarked le (B.map σ.toEmbedding)) (N - c + S₀ - (E₀ + 2))) ≤ 1 / K)
    (misses : ∀ o, ¬Ambiguous o → (search o).pr (¬· = some (g o)) ≤ miss)
    (errs : ∀ o, ¬Ambiguous o → ((search o).pr fun a => a ≠ none ∧ a ≠ some (g o)) ≤ wrong)
    (tail₁ : tailFits S (S + 1 - S₀) miss K) (tail₂ : tailFits S₀ (E₀ + 1) x K) (tail₃ : tailFits S (E₁ + 1) (x + wrong) K) :
    (tolerantPass le few Y (Y.restrict ⇑(widen le g)⁻¹) search).pr (· ≠ graph g) ≤ 4 / K := by
  have K0 := (tailFits_range tail₁).2.2
  have many := pr_many_wrong (place := castLEEmb few) rare wrong0 errs (by simpa using tail₃)
  have lacks := pr_few_right (place := castLEEmb few) (Fine := fun B => FewZeros Y (withMarked le B) (N - c + S₀ - (E₀ + 2))) rare misses
    (by positivity) fine (by simpa using tail₁) tail₂
  refine ((Law.pr_mono (sample (castLEEmb few) search) fun found => ?_).trans (Law.pr_or_le _ _ _)).trans ((add_le_add many lacks).trans_eq (by ring))
  refine fun fails => or_iff_not_imp_left.2 fun many ⟨B, size, fine, ambiguous, covered⟩ => fails ?_
  have image (o : Fin c) : widen le g (castLE le o) = castLE le (g o) := widen_low le g o
  suffices h : GoodGuesses Y (widen le g) (guesses le few found) E₁ from
    funext₂ fun i j => by simp only [h.decoded_iff, image, Fin.castLE_inj, graph]
  refine ⟨?_, ?_, by simpa using range.2, by simpa using checks, fun v mem o o' zero => ?_⟩
  · rintro o j j' (⟨high, e⟩ | ⟨k, place, e⟩) (⟨high', e'⟩ | ⟨k', place', e'⟩)
    · exact e.symm.trans e'
    · exact absurd (place' ▸ (found.1 _).2) high
    · exact absurd (place ▸ (found.1 _).2) high'
    · obtain rfl : k = k' := by simpa using place.trans place'.symm
      exact Option.some.inj (e.symm.trans e')
  · refine le_trans ?_ (Nat.le_of_lt_succ (not_le.1 many))
    refine le_trans (card_le_card ?_) (card_image_le (f := fun k => (castLE le (found.1 (castLE few k)), castLE le ((found.2 k).getD 0))))
    rintro ⟨o, j⟩ mem
    simp only [mem_filter, mem_univ, true_and, mem_image] at mem ⊢
    obtain ⟨⟨high, rfl⟩ | ⟨k, rfl, e⟩, ne⟩ := mem
    · exact absurd (widen_high le g high).symm ne
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨k, by simpa [ha, image] using ne, by simp [ha]⟩
  refine fine.eq_zero mem ({o, o'} ∪ (B.filter Ambiguous).map (castLEEmb le)) ?_ fun i inside out => ?_
  · have := (card_union_le {o, o'} ((B.filter Ambiguous).map (castLEEmb le))).trans (add_le_add card_le_two ((card_map _).trans_le ambiguous))
    rw [card_withMarked]; omega
  refine zero i ?_ (fun e => out (by simp [e])) fun e => out (by simp [e])
  by_cases low : i < c
  · obtain ⟨a, rfl⟩ : ∃ a, castLE le a = i := ⟨⟨i, low⟩, rfl⟩
    have inside := (mem_withMarked le).1 inside a rfl
    obtain ⟨k, place, right⟩ := covered a inside fun h => out (by simp [inside, h])
    exact .inr ⟨k, congrArg _ place, by rw [right, image]; rfl⟩
  · exact .inl ⟨low, (widen_high le g low).symm⟩

end EkexMemory
