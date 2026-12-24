import EkexMemory.Run.Forms
import EKEX.Run.Lengthening

/-! # The final phase, with all openings in sight

Alice knows a short member of only one of her two cosets, but the other has one too, inherited from the last commitment. Seen with
both, the final phase treats the two cosets alike. -/

noncomputable section
namespace EkexMemory
open Matrix EKEX EKEX.Run
variable {n last : ℕ}

/-! ## Bob's last answer -/

/-- Applies `M` to the value of an opening. -/
def onValue (M : Matrix (Fin 8) (Fin 8) 𝔽) : (Fin 8 ⊕ Fin n → 𝔽) →ₗ[𝔽] Fin 8 ⊕ Fin n → 𝔽 where
  toFun z := Sum.elim (M *ᵥ fun i => z (.inl i)) fun k => z (.inr k)
  map_add' _ _ := funext (Sum.rec (congrFun (mulVec_add M _ _)) fun _ => rfl)
  map_smul' c _ := funext (Sum.rec (congrFun (mulVec_smul M c _)) fun _ => rfl)

/-- The code of the answer, and the signs of its opening. -/
abbrev Answer (n : ℕ) : Type := Code 53 (Fin 8 ⊕ Fin n) × (Fin n → Bool)

/-- Bob's answer to a commitment with the code `C` and the signs `w₀`, if he applies `M` to its value. -/
def answerLaw (M : Matrix (Fin 8) (Fin 8) 𝔽) (C : Code 53 (Fin 8 ⊕ Fin n)) (w₀ : Fin n → Bool) : Law (Answer n) :=
  (unif _).bind fun w => law fun π => (push (onValue M) (push (signed (after _ (carrying π w₀ w))) C), w)

theorem lastAnswer_commit (s : Story last) (C) (x : Values) (w₀ : Fin n → Bool) :
    lastAnswer s.bob (commit C (opening (withForms x) w₀)) =
      (answerLaw (s.bob.script.turn last) C w₀).map fun A => commit A.1 (opening (withForms (s.change last x)) A.2) := by
  rw [lastAnswer, law, show unif (Mask n) = _ from unif_masks w₀, ← s.turn_withForms]
  generalize s.bob.script.turn last = M, s.bob.script.shift last = c
  simp only [answerLaw, Law.bind_map, law_map, push_push]
  refine Law.bind_congr _ fun w => law_congr fun π => (map_commit (onValue M ∘ₗ signed (after _ (carrying π w₀ w))) fun z => ?_).trans
    (congrArg (commit _) (carrying_apply π _ w₀ w))
  ext (i | k) <;> simp [onValue, Mask.apply, after, signsAfter, Function.comp_def, ← Pi.zero_def]

/-! ## Alice's cosets -/

/-- The coordinates of the cosets. -/
abbrev Twelve (n : ℕ) : Type := Fin 12 ⊕ Fin n

/-- Where each of the twelve marked coordinates comes from: it is one of the four new ones, or of the eight old ones. -/
def places (a : Bool) : Fin 12 ≃ Fin 4 ⊕ Fin 8 :=
  .ofBijective (if a then ![.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7]
    else ![.inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 0, .inr 1, .inr 2, .inr 3]) (by cases a <;> decide +kernel)

def arrangement (a : Bool) : Twelve n ≃ Fin 4 ⊕ Fin 8 ⊕ Fin n := ((places a).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)

theorem arrange_eq (a α) (z : Fin 8 ⊕ Fin n → 𝔽) : arrange a α z = Sum.elim α z ∘ arrangement a := by
  ext (k | i)
  · cases a <;> fin_cases k <;> rfl
  · rfl

/-- The code `X` lengthened by a uniform frame, with the four new coordinates where Alice would put them. -/
def extended (a : Bool) (X : Code 53 (Fin 8 ⊕ Fin n)) : Law (Code 53 (Twelve n)) :=
  (randomFrame X 4).map fun f => (lengthen X f).restrict (arrangement a)

/-- The code of the cosets, when her mask turns the signs of the answer into `w`. -/
def finalCode (a : Bool) (w : Fin n → Bool) (A : Answer n) : Law (Code 53 (Twelve n)) :=
  (extended a A.1.dual).bind fun X => law fun π => push (signed (after _ (carrying π A.2 w))) X

/-- The short member of coset `k`, in which the forms have the values `v k`. -/
def member (v : Bool → Values) (w : Bool → Fin n → Bool) (k : Bool) : Twelve n → 𝔽 :=
  opening (threeBlocks k (block k (withForms (v k))) 0 (block (!k) (withForms (v k)))) (w k)

def cosetsOf (X : Code 53 (Twelve n)) (z : Bool → Twelve n → 𝔽) : Cosets n := ⟨X, fun j => representative X (z j)⟩

theorem mem_push_signed {I : Type} [Fintype I] {g : Signed I} {C : Code 53 I} {y} :
    y ∈ push (signed g) C ↔ ∃ c ∈ C, signed g c = y := by
  rw [push_signed, mem_flip, mem_restrict_equiv]
  exact ⟨fun h => ⟨_, h, by ext; simp⟩, by rintro ⟨c, hc, rfl⟩; simpa using hc⟩

theorem mem_final {X : Code 53 (Fin 8 ⊕ Fin n)} {f a} {g : Mask n} {y} :
    y ∈ push (signed (after _ g)) ((lengthen X f).restrict (arrangement a)) ↔
      ∃ x ∈ X, ∃ α, y = g.apply (arrange a α (x + ∑ i, α i • f i)) := by
  simp only [mem_push_signed, LinearCode.mem_restrict, mem_lengthen, mask_eq, arrange_eq]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, hc, fun i => c (.inl i), by rw [sub_add_cancel]; exact congrArg (fun c => signed _ (c ∘ _)) (Sum.elim_comp_inl_inr c).symm⟩
  · rintro ⟨x, hx, α, rfl⟩
    exact ⟨_, ⟨_, by simpa only [Sum.elim_comp_inr, Sum.elim_inl, add_sub_cancel_right] using hx, rfl⟩, rfl⟩

theorem representative_congr {I : Type} [Coordinates I] {X : Code 53 I} {y z} (h : y - z ∈ X) :
    representative X z = representative X y :=
  have rep := representative_eq_iff.1 (rfl : representative X y = _)
  representative_eq_iff.2 ⟨by simpa using X.add_mem rep.1 h, rep.2⟩

/-- **Both cosets have a short member,** with uniform signs. -/
theorem aliceCosets_commit (s : Story last) (A : Answer n) :
    aliceCosets s.alice (commit A.1 (opening (withForms (s.change last (s.held last))) A.2)) = (unif _).bind fun w =>
      (finalCode s.a (w !s.a) A).map fun X => (cosetsOf X (member s.inCoset w), member s.inCoset w s.a) := by
  obtain ⟨C, w₀⟩ := A
  let e : (Bool → Fin n → Bool) × Equiv.Perm (Fin n) ≃ Mask n × (Fin n → Bool) :=
    { toFun t := (carrying t.2 w₀ (t.1 !s.a), t.1 s.a)
      invFun t := (fun j => if j = s.a then t.2 else fun i => t.1.2 i ^^ w₀ (t.1.1 i), t.1.1)
      left_inv t := Prod.ext (by ext j i; cases s.a <;> cases j <;> simp [carrying]) rfl
      right_inv t := by simp [carrying] }
  refine Law.ext' fun φ => ?_
  simp only [aliceCosets, finalCode, extended, Law.ex_bind, Law.ex_map, ex_law, Law.ex_comm (unif _) (randomFrame _ _)]
  refine Law.ex_congr (randomFrame C.dual 4) fun f => ?_
  rw [← ex_unif_equiv e, ex_unif_pair]
  refine Law.ex_congr _ fun w => Law.ex_congr _ fun π => congrArg φ ?_
  let g : Mask n := carrying π w₀ (w !s.a)
  let X := push (signed (after _ g)) ((lengthen C.dual f).restrict (arrangement s.a))
  let z := opening (withForms (s.change last (s.held last))) w₀
  let added : Fin 8 ⊕ Fin n → 𝔽 := Sum.elim (withForms s.alice.shift) 0
  have span : Submodule.span 𝔽 {y | ∃ x ∈ C.dual, ∃ α, y = g.apply (arrange s.a α (x + ∑ i, α i • f i))} = X :=
    (congrArg _ (Set.ext fun _ => mem_final.symm)).trans (Submodule.span_eq X)
  have own : opening (threeBlocks s.a (block s.a (withForms s.alice.own)) 0 (block (!s.a) (withForms s.alice.own))) (w s.a) =
      member s.inCoset w s.a := by rw [member, Story.inCoset, ite_eq_left rfl]; rfl
  have derived : member s.inCoset w (!s.a) = g.apply (arrange s.a 0 (z + added)) := by
    have : z + added = opening (withForms (s.inCoset !s.a)) w₀ := by
      rw [Story.inCoset, ite_eq_right (by simp), withForms_add]
      exact funext (Sum.rec (fun _ => rfl) fun _ => add_zero _)
    rw [this]
    refine Eq.trans ?_ (carrying_apply π _ w₀ _).symm
    cases s.a <;> rfl
  refine Prod.ext (congrArg₂ Cosets.mk span (funext fun j => (congrArg (representative · _) span).trans ?_)) own
  by_cases h : j = s.alice.bit
  · rw [ite_eq_left h, h]
    exact congrArg _ own
  · rw [ite_eq_right h, show j = !s.a from Bool.eq_not_of_ne h, derived]
    refine (representative_congr (y := g.apply (arrange s.a 0 (echelon C *ᵥ z + added)))
      (mem_final.2 ⟨echelon C *ᵥ z - z, echelon_mulVec_eq_iff.1 (by simp), 0, ?_⟩)).symm
    simp only [mask_eq, ← map_sub, arrange_eq]
    exact congrArg _ (funext fun i => by rcases h : arrangement s.a i with _ | _ <;> simp [h])

/-! ## Bob's samples -/

/-- The vector μ and the noise vector of a sample. -/
abbrev SampleNoise (n : ℕ) : Type := (Fin 4 → 𝔽) × (Fin n → 𝔽)

/-- Bob's short vector. -/
def short (b : Fin 8 → Bool) (c : SampleNoise n) : Twelve n → 𝔽 :=
  let marked (j : Bool) := forms 4 *ᵥ (c.1 * block j fun i => sign (b i))
  Sum.elim (threeBlocks false (marked false) (marked true) 0) c.2

/-- The vector μ, the syndrome of `vector`, and the noise under each coset. -/
def opened (X : Code 53 (Twelve n)) (w : Bool → Fin n → Bool) (c : SampleNoise n) (vector : Twelve n → 𝔽) : Sample n :=
  (c.1, echelon X *ᵥ vector, fun j => c.2 ⬝ᵥ fun k => sign (w j k))

/-- The sample with the vector μ, the syndrome and the noise in `t`. -/
def sampleOf (v : Closing) (w : Bool → Fin n → Bool) (t : Sample n) : Sample n :=
  (t.1, t.2.1, fun j => t.1 ⬝ᵥ block j v.2.2 + t.2.2 j - member v.2.1 w j ⬝ᵥ t.2.1)

theorem decrypt_sampleOf (s : Story last) (w : Bool → Fin n → Bool) (t : Sample n) :
    (sampleOf s.closing w t).decrypt s.alice.bit (member s.inCoset w s.a) = (t.1, t.1 ⬝ᵥ s.plain + t.2.2 s.a) :=
  Prod.ext rfl (sub_add_cancel ..)

theorem bobSample_cosetsOf (ℓ₁ ℓ₂ : ℕ) (s : Story last) (X) (w : Bool → Fin n → Bool) :
    bobSample ℓ₁ ℓ₂ s.bob (cosetsOf X (member s.inCoset w)) =
      ((unif _).prod (noise 53 n ℓ₁ ℓ₂)).map fun c => sampleOf s.closing w (opened X w c (short s.b c)) := by
  rw [Law.prod, Law.bind_map]
  refine Law.bind_congr _ fun μ => Law.map_congr (noise ..) fun e => Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  show representative X (member s.inCoset w j) ⬝ᵥ short s.b (μ, e) + μ ⬝ᵥ (block j fun i => s.coins.2 i 0) =
    μ ⬝ᵥ block j s.closing.2.2 + (e ⬝ᵥ fun k => sign (w j k)) - member s.inCoset w j ⬝ᵥ echelon X *ᵥ short s.b (μ, e)
  have dot : member s.inCoset w j ⬝ᵥ short s.b (μ, e) =
      block j (s.inCoset j) ⬝ᵥ (μ * block j fun i => sign (s.b i)) + e ⬝ᵥ fun k => sign (w j k) :=
    (sumElim_dotProduct_sumElim ..).trans (congrArg₂ _
      ((threeBlocks_dot j _ _ fun j => forms 4 *ᵥ (μ * block j fun i => sign (s.b i))).trans (block_dot_forms ..))
      (dotProduct_comm (fun k => sign (w j k)) e))
  have plain : μ ⬝ᵥ block j s.closing.2.2 =
      block j (s.inCoset j) ⬝ᵥ (μ * block j fun i => sign (s.b i)) + μ ⬝ᵥ block j fun i => s.coins.2 i 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_add_distrib
    have offset : (form (last + 1) (if j then i.natAdd 4 else i.castAdd 4)).j = j := by cases j <;> fin_cases i <;> rfl
    simp only [block, Story.closing, Story.answer, Pi.mul_apply, offset]
    generalize (if j then i.natAdd 4 else i.castAdd 4) = k
    cases s.b k <;> simp <;> ring
  rw [representative, sub_dotProduct, dotProduct_mulVec, dot, plain]
  ring

end EkexMemory
