import EKEX.Run.Lengthening

/-! # The final phase, with both openings in sight

Bob knows a short member of only one of his two cosets, but the other has one too, inherited from Alice. Seen with both, the
final phase treats the two cosets alike. -/

noncomputable section
namespace EKEX.Run
open Matrix
variable {n last : ℕ}

/-- The coordinates of the final phase. -/
abbrev Final (n : ℕ) : Type := Fin 6 ⊕ Fin n

def places (b : Bool) : Fin 6 → Fin 2 ⊕ Fin 4 :=
  if b then ![.inl 0, .inl 1, .inr 2, .inr 3, .inr 0, .inr 1] else ![.inr 0, .inr 1, .inl 0, .inl 1, .inr 2, .inr 3]

theorem places_bijective (b : Bool) : Function.Bijective (places b) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨by unfold Function.Injective; cases b <;> decide, by simp⟩

def arrangement (b : Bool) : Final n ≃ Fin 2 ⊕ Fin 4 ⊕ Fin n := 
  ((Equiv.ofBijective _ (places_bijective b)).sumCongr (.refl _)).trans (Equiv.sumAssoc _ _ _)

theorem arrange_eq (b α) (z : Fin 4 ⊕ Fin n → F) : arrange b α z = Sum.elim α z ∘ arrangement b := by
  ext (k | i)
  · cases b <;> fin_cases k <;> rfl
  · rfl

/-- The code `X` lengthened by a uniform frame, with the two new coordinates where Bob would put them. -/
def extended (b : Bool) (X : Code 37 (Fin 4 ⊕ Fin n)) : Law (Code 37 (Final n)) :=
  (randomFrame X 2).map fun f => (lengthen X f).restrict (arrangement b)

/-- Bob's last code, when his mask turns the signs `w` into `w'`. -/
def finalCode (b : Bool) (w w' : Fin n → Bool) (C : Code 37 (Fin 4 ⊕ Fin n)) : Law (Code 37 (Final n)) :=
  (extended b C.dual).bind fun X => law fun π => push (signed (after _ (carrying π w w'))) X

/-- The short member of coset `j`. It has the final number `v j` on pair `j`, `u j` on the third pair, and the signs `w j`. -/
def member (v u : Bool → Fin 2 → F) (w : Bool → Fin n → Bool) (j : Bool) : Final n → F :=
  opening (if j then threePairs 0 (v j) (u j) else threePairs (v j) 0 (u j)) (w j)

/-- The two final numbers, when the last commitment holds `x`. -/
def finalNumbers (bob : Secrets last) (x : Value) (j : Bool) : Fin 2 → F :=
  if bob.1 then (if j then x.second - (bob.η 1).second else (bob.η 1).first)
  else if j then -(2⁻¹ : F) • (bob.η 0).second else x.first

/-- The final number that Alice believes she chose. -/
def claim (alice : Secrets last) : Fin 2 → F := if alice.1 then -(2⁻¹ : F) • (alice.ξ (-1)).second else (alice.ξ 0).first

def cosetsOf (X : Code 37 (Final n)) (z : Bool → Final n → F) : Cosets n := ⟨X, fun j => representative X (z j)⟩

theorem mem_push_signed {I : Type} [Fintype I] {g : Signed I} {C : Code 37 I} {y} :
    y ∈ push (signed g) C ↔ ∃ c ∈ C, signed g c = y := by
  rw [push_signed, mem_flip, mem_restrict_equiv]
  exact ⟨fun h => ⟨_, h, by ext; simp⟩, by rintro ⟨c, hc, rfl⟩; simpa using hc⟩

theorem mem_final {X : Code 37 (Fin 4 ⊕ Fin n)} {f b} {g : Mask n} {y} :
    y ∈ push (signed (after _ g)) ((lengthen X f).restrict (arrangement b)) ↔
      ∃ x ∈ X, ∃ α, y = g.apply (arrange b α (x + ∑ i, α i • f i)) := by
  simp only [mem_push_signed, LinearCode.mem_restrict, mem_lengthen, mask_eq, arrange_eq]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, hc, fun i => c (.inl i), by rw [sub_add_cancel]; exact congrArg (fun c => signed _ (c ∘ _)) (Sum.elim_comp_inl_inr c).symm⟩
  · rintro ⟨x, hx, α, rfl⟩
    exact ⟨_, ⟨_, by simpa only [Sum.elim_comp_inr, Sum.elim_inl, add_sub_cancel_right] using hx, rfl⟩, rfl⟩

theorem representative_congr {I : Type} [Coordinates I] {X : Code 37 I} {y z} (h : y - z ∈ X) :
    representative X z = representative X y :=
  have rep := representative_eq_iff.1 (rfl : representative X y = _)
  representative_eq_iff.2 ⟨by simpa using X.add_mem rep.1 h, rep.2⟩

/-- **Both cosets have a short member,** with uniform signs. -/
theorem bobCosets_commit (bob : Secrets last) (C) (x : Value) (w₀ : Fin n → Bool) :
    bobCosets bob (commit C (opening x w₀)) = (unif _).bind fun w => (unif _).bind fun u =>
      (finalCode bob.1 w₀ (w bob.1) C).map fun X =>
        (cosetsOf X (member (finalNumbers bob x) u w), member (finalNumbers bob x) u w !bob.1) := by
  obtain ⟨b, B⟩ := bob
  let shift (j : Bool) : Fin 2 → F := if j = b then (if b then x.first else x.second) else 0
  let e : (Bool → Fin n → Bool) × (Bool → Fin 2 → F) × Equiv.Perm (Fin n) ≃ Mask n × (Bool → Fin 2 → F) × (Fin n → Bool) :=
    { toFun t := (carrying t.2.2 w₀ (t.1 b), t.2.1 - shift, t.1 !b)
      invFun t := (fun j => if j = b then fun i => t.1.2 i ^^ w₀ (t.1.1 i) else t.2.2, t.2.1 + shift, t.1.1)
      left_inv t := Prod.ext (by ext j i; cases b <;> cases j <;> simp [carrying]) (Prod.ext (sub_add_cancel ..) rfl)
      right_inv t := by simp [carrying] }
  refine Law.ext' fun φ => ?_
  simp only [bobCosets, finalCode, extended, Law.ex_bind, Law.ex_map, ex_law, Law.ex_comm (unif _) (randomFrame _ _)]
  refine Law.ex_congr _ fun f => ?_
  rw [← ex_unif_equiv e]
  simp only [ex_unif_pair]
  refine Law.ex_congr _ fun w => Law.ex_congr _ fun u => Law.ex_congr _ fun π => congrArg φ ?_
  let g : Mask n := carrying π w₀ (w b)
  let X := push (signed (after _ g)) ((lengthen C.dual f).restrict (arrangement b))
  have span : Submodule.span F {y | ∃ x ∈ C.dual, ∃ α, y = g.apply (arrange b α (x + ∑ i, α i • f i))} = X :=
    (congrArg _ (Set.ext fun _ => mem_final.symm)).trans (Submodule.span_eq X)
  have own : opening (if b then threePairs (Secrets.η (b, B) 1).first 0 ((u - shift) false)
      else threePairs 0 (-(2⁻¹ : F) • (Secrets.η (b, B) 0).second) ((u - shift) true)) (w !b) =
      member (finalNumbers (b, B) x) u w !b := by cases b <;> simp [member, finalNumbers, shift]
  let added : Final n → F := Sum.elim (threePairs 0 (if b then -(Secrets.η (b, B) 1).second else 0) ((u - shift) b)) 0
  have derived : member (finalNumbers (b, B) x) u w b = g.apply (arrange b 0 (opening x w₀)) + added := by
    ext (k | i)
    · cases b <;> fin_cases k <;>
        simp [member, finalNumbers, shift, added, opening, Mask.apply, arrange, threePairs, sub_eq_add_neg]
    · simp [member, added, opening, Mask.apply, arrange, g, carrying, ← sign_xor]
  refine Prod.ext (congrArg₂ Cosets.mk span (funext fun j => (congrArg (representative · _) span).trans ?_)) own
  by_cases h : j = b
  · rw [ite_eq_left h, h, derived]
    refine (representative_congr (y := g.apply (arrange b 0 (echelon C *ᵥ opening x w₀)) + added)
      (mem_final.2 ⟨echelon C *ᵥ opening x w₀ - opening x w₀, echelon_mulVec_eq_iff.1 (by simp), 0, ?_⟩)).symm
    simp only [add_sub_add_right_eq_sub, mask_eq, ← map_sub, arrange_eq]
    exact congrArg _ (funext fun i => by rcases h : arrangement b i with _ | _ <;> simp [h])
  · rw [ite_eq_right h, Bool.eq_not_of_ne h]
    exact congrArg _ own

/-- Alice's short vector. -/
def short (a : Bool) (μ : Fin 2 → F) (e : Fin n → F) : Final n → F := Sum.elim (if a then threePairs 0 μ 0 else threePairs μ 0 0) e

/-- The sample that has the syndrome `s.1` and decrypts to `s.2 j` with `z j`. -/
def sampleOf (z : Bool → Final n → F) (s : Sample n) : Sample n := (s.1, fun j => s.2 j - z j ⬝ᵥ s.1)

/-- What a sample decrypts to: a small number, and under Alice's coset a multiple of the error `d` of her claim. -/
def plain (a : Bool) (d : Fin 2 → F) (w : Bool → Fin n → Bool) (μ : Fin 2 → F) (e : Fin n → F) (j : Bool) : F :=
  (e ⬝ᵥ fun i => sign (w j i)) + if j = a then μ ⬝ᵥ d else 0

theorem aliceSample_cosetsOf (ℓ₁ ℓ₂ : ℕ) (alice : Secrets last) (X v u) (w : Bool → Fin n → Bool) :
    aliceSample ℓ₁ ℓ₂ alice (cosetsOf X (member v u w)) = ((noise 37 n ℓ₁ ℓ₂).prod (unif _)).map fun c =>
      sampleOf (member v u w) (echelon X *ᵥ short alice.1 c.2 c.1, plain alice.1 (v alice.1 - claim alice) w c.2 c.1) := by
  rw [Law.prod, Law.bind_map]
  refine Law.bind_congr _ fun e => law_congr fun μ => Prod.ext rfl (funext fun j => ?_)
  show representative X (member v u w j) ⬝ᵥ short alice.1 μ e - (if j = alice.1 then μ ⬝ᵥ claim alice else 0) =
    plain alice.1 _ w μ e j - member v u w j ⬝ᵥ echelon X *ᵥ short alice.1 μ e
  rw [representative, sub_dotProduct, dotProduct_mulVec, sub_right_comm, sub_left_inj]
  generalize claim alice = χ
  have pairs (x y z x' y' z' : Fin 2 → F) : threePairs x y z ⬝ᵥ threePairs x' y' z' = x ⬝ᵥ x' + y ⬝ᵥ y' + z ⬝ᵥ z' := by
    simp [threePairs]; ring
  rw [dotProduct_comm, member, short, opening, sumElim_dotProduct_sumElim, plain, dotProduct_sub]
  cases alice.1 <;> cases j <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, pairs, zero_dotProduct, dotProduct_zero] <;> ring

/-- Masking the lengthened code is like lengthening the masked code. -/
theorem close_mask_extended {h : ℕ} (large : 600 ≤ h) (le : 2 * h + 2 ≤ 4 + n) (b : Bool) (g : Mask n) :
    Close (slip + slip)
      ((randomCode 37 _ h).bind fun X => (extended b X).map fun Y => (X, push (signed (after _ g)) Y))
      ((randomCode 37 _ h).bind fun X => (extended b (push (signed (after _ g)) X)).map fun Y => (X, Y)) := by
  have close := (close_lengthen_hull (p := 37) (I := Fin 4 ⊕ Fin n) (h := h) (e := 2) (by omega) (by simpa) (by simp; omega)).mono slip_div_le
  have uniform {I : Type} {h : ℕ} [Coordinates I] (g : Signed I) : (randomCode 37 I h).map (push (signed g)) = randomCode 37 I h := by
    conv_rhs => rw [← randomCode_flip g.2, ← randomCode_restrict g.1, Law.map_map]
    exact Law.map_congr _ fun _ => push_signed g
  let unmask (X : Code 37 (Fin 4 ⊕ Fin n)) := (flip (after _ g).2 X).restrict (after (Fin 4) g).1.symm
  have inverse (X) : unmask (push (signed (after _ g)) X) = X := by simp only [unmask, push_signed, flip_flip, restrict_symm]
  have arranged (L : Code 37 (Fin 2 ⊕ Fin 4 ⊕ Fin n)) :
      (push (signed (after _ (after _ g))) L).restrict (arrangement b) = push (signed (after _ g)) (L.restrict (arrangement b)) := by
    have (c : Fin 2 ⊕ Fin 4 ⊕ Fin n → F) : signed (after _ (after _ g)) c ∘ arrangement b = signed (after _ g) (c ∘ arrangement b) := by
      ext (k | i)
      · rcases h : places b k with _ | _ <;> simp [arrangement, after, signsAfter, h]
      · rfl
    ext y
    simp only [LinearCode.mem_restrict, mem_push_signed, exists_exists_and_eq_and, this]
  have shortened (L : Code 37 (Fin 2 ⊕ Fin 4 ⊕ Fin n)) :
      shorten (push (signed (after _ (after _ g))) L) = push (signed (after _ g)) (shorten L) := by
    ext c
    simp only [mem_shorten, push_signed, mem_flip, mem_restrict_equiv]
    exact iff_of_eq (congrArg (· ∈ L) (funext (Sum.rec (fun _ => mul_zero _) fun _ => rfl)))
  have left := close.map fun L => (shorten L, push (signed (after _ g)) (L.restrict (arrangement b)))
  have right := close.map fun L => (unmask (shorten L), L.restrict (arrangement b))
  rw [← uniform (after (Fin 4) g), ← uniform (after (Fin 2) (after (Fin 4) g))] at right
  simp only [Law.bind_map, Law.map_bind, Law.map_map, shorten_lengthen, arranged, shortened, inverse] at left right
  exact left.trans right.symm

end EKEX.Run
