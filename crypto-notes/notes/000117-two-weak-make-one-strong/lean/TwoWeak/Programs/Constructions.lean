import TwoWeak.Programs.Efficient
import TwoWeak.Statements.Amplification
import Shared.Probability.Fourier.Definitions

/-!
# The constructions are efficient

Products, XORs and whitening keys keep a family efficient. So do the changes by which Section 6.4 and Proposition 10.5 spoil a
pseudorandom family.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Equiv Programs
variable {N : Type} {G : ℕ → Type} {n ℓ m : ℕ → ℕ} {sides : Sides}

/-! ## Drawing the keys -/

namespace Programs
variable {X Y : ℕ → Type} [∀ κ, Finite (X κ)] [∀ κ, Nonempty (X κ)] [∀ κ, Coded (X κ)] [∀ κ, Finite (Y κ)] [∀ κ, Nonempty (Y κ)]
  [∀ κ, Coded (Y κ)]

theorem samplable_block (hn : PolyTime n) : Samplable fun κ => unif (Block (n κ)) :=
  let bits {n : ℕ} : Str n ≃ Block n := .piCongrRight fun _ => BitType.toBool
  ⟨n, fun _ r i => F2.toBool (r i), hn, efficient_iff.2 (by polytime), fun _ => ((law_equiv bits fun x => x).trans law_id).symm⟩

theorem samplable_pair (hX : Samplable fun κ => unif (X κ)) (hY : Samplable fun κ => unif (Y κ)) :
    Samplable fun κ => unif (X κ × Y κ) :=
  samplable_iff.2 (((samplable_iff.1 hX).prod (samplable_iff.1 hY)).congr fun _ => Law.ext' ex_unif_pair)

theorem samplable_tuple (hX : Samplable fun κ => unif (X κ)) (hm : PolyTime m) : Samplable fun κ => unif (Fin (m κ) → X κ) :=
  samplable_iff.2 (((samplable_iff.1 hX).iid (.fin hm.ptime)).congr fun _ => unif_fun ..)

end Programs

namespace Family.IsEfficient

/-! ## Any access model -/

section General
variable {F F' : Family G} {A : ∀ κ, Access N (G κ)}

/-- A family is efficient if its members can be simulated with the help of those of an efficient family. -/
theorem derived (h : F.IsEfficient A) (hA : IsUniformAccess A) (keys : Samplable fun κ => unif (F'.Key κ))
    (members : ∀ δ, SimulatesMembers F A δ → SimulatesMembers F' A δ) : F'.IsEfficient A :=
  let ⟨_, δ, small, simulates⟩ := (isEfficient_iff hA).1 h
  (isEfficient_iff hA).2 ⟨keys, δ, small, members δ simulates⟩

variable [∀ κ, Group (G κ)]

protected theorem product (h : F.IsEfficient A) (hA : IsUniformAccess A) (products : SimulatesProducts A) (hm : PolyTime m) :
    (F.product m).IsEfficient A := by
  refine h.derived hA (samplable_tuple h.keys hm) fun δ member α _ _ e E κ K hκ hK tolerated => ?_
  exact (products (fun a j => F.member (κ a) (K a j)) hκ (.finRange (hm.call hκ))
    (member hκ.weaken (PTime.unlam hK) fun p => tolerated p.1)).congr fun a => congrArg List.prod List.ofFn_eq_map

/-- One more block of the key decides whether the member is replaced by the identity. -/
theorem or_one (h : F.IsEfficient A) (hA : IsUniformAccess A) (products : SimulatesProducts A) (hn : PolyTime n)
    {bad : ∀ κ, Block (n κ) → Bool} (test : Efficient bad) :
    IsEfficient ⟨fun κ => Block (n κ) × F.Key κ, fun κ K => if bad κ K.1 then 1 else F.member κ K.2⟩ A := by
  refine h.derived hA (samplable_pair (samplable_block hn) h.keys) fun δ member α _ _ e E κ K hκ hK tolerated => ?_
  have factors : PTime e fun a => if bad (κ a) (K a).1 then [] else [(K a).2] :=
    .ite (.eq (test.call hκ (PTime.fst hK)) (.const true)) .nil (.cons (PTime.snd hK) .nil)
  exact (products (fun a => F.member (κ a)) hκ factors (member hκ.weaken .var fun p => tolerated p.1)).congr fun a => by
    dsimp only
    split_ifs <;> simp

end General

/-! ## Functions -/

section Functions
variable {F : Family fun κ => Block (n κ) → Block (ℓ κ)}

protected theorem xor (h : F.IsEfficient (functions n ℓ)) (hn : PolyTime n) (hℓ : PolyTime ℓ) (hm : PolyTime m) :
    (F.xor m).IsEfficient (functions n ℓ) := by
  simp only [Family.xor, ← List.sum_ofFn]
  exact IsEfficient.product (G := fun κ => FunctionGroup (n κ) (ℓ κ)) h (isUniformAccess_functionGroup hn hℓ)
    (simulatesProducts_functionGroup hn hℓ) hm

protected theorem whitenInput (h : F.IsEfficient (functions n ℓ)) (hn : PolyTime n) (hℓ : PolyTime ℓ) :
    F.whitenInput.IsEfficient (functions n ℓ) :=
  h.derived (isUniformAccess_function hn hℓ) (samplable_pair (samplable_block hn) h.keys)
    fun _ member _ _ _ _ _ _ _ hκ hK tolerated => (member hκ (PTime.snd hK) tolerated).withOffset (PTime.fst hK)

/-- One more block of the key decides whether the member is replaced by the zero function. -/
theorem or_zero (h : F.IsEfficient (functions n ℓ)) (hn : PolyTime n) (hℓ : PolyTime ℓ) {bad : ∀ κ, Block (n κ) → Bool}
    (test : Efficient bad) :
    IsEfficient ⟨fun κ => Block (n κ) × F.Key κ, fun κ K => if bad κ K.1 then 0 else F.member κ K.2⟩ (functions n ℓ) :=
  or_one (G := fun κ => FunctionGroup (n κ) (ℓ κ)) h (isUniformAccess_functionGroup hn hℓ) (simulatesProducts_functionGroup hn hℓ)
    hn test

end Functions

/-! ## Ciphers -/

variable {F : Family fun κ => Perm (Block (n κ))}

protected theorem whitenEnds (h : F.IsEfficient (ciphers sides n)) (hn : PolyTime n) :
    F.whitenEnds.IsEfficient (ciphers sides n) :=
  h.derived (isUniformAccess_permutation sides hn)
    (samplable_pair (samplable_pair (samplable_block hn) (samplable_block hn)) h.keys)
    fun _ member _ _ _ _ _ _ _ hκ hK tolerated =>
      (member hκ (PTime.snd hK) tolerated).withOffsets (PTime.fst hK).fst (PTime.fst hK).snd

/-- A test of the image of `0` decides whether the member is kept or replaced by the identity. -/
theorem keep_if (h : F.IsEfficient (ciphers sides n)) (hn : PolyTime n) {c : ∀ κ, Block (n κ) → Prop} [∀ κ y, Decidable (c κ y)]
    (test : PDec (ext enc fun κ => Block (n κ)) fun p => c p.1 p.2) :
    IsEfficient ⟨F.Key, fun κ K => if c κ (F.member κ K 0) then F.member κ K else 1⟩ (ciphers sides n) := by
  refine h.derived (isUniformAccess_permutation sides hn) h.keys fun δ member α _ _ e E κ K hκ hK tolerated => ?_
  have bits := Listed.fin (hn.call hκ)
  obtain ⟨forward, backward⟩ := (simulates_permutation_iff (hn.call hκ)).1 (member hκ hK tolerated)
  have either {f : ∀ a, Block (n (κ a)) → Block (n (κ a))} (hf : Computes e E f) :
      Computes e E fun a x => if c (κ a) (F.member (κ a) (K a) 0) then f a x else x :=
    .test (c := fun a => c (κ a)) (test.pull _ (PTree.ext_map hκ _))
      (forward.comp (f := fun _ _ => 0) (.zero bits bits)) hf (.id bits)
  refine (simulates_permutation_iff (hn.call hκ)).2 ⟨(either forward).congr ?_, fun two => (either (backward two)).congr ?_⟩ <;>
    intro a x <;> dsimp only <;> split_ifs <;> rfl

end Family.IsEfficient

end TwoWeak
