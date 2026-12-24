import QuantumIdealCipher.Background.Feistel
import QuantumIdealCipher.Worlds.Realizations
import QuantumIdealCipher.Worlds.Permutations
import QuantumIdealCipher.Worlds.LastKey

/-! # The Feistel network and the Even–Mansour cipher as networks

The four ideal objects of the theorems are uniformly random oracles of the corresponding shapes. Each construction
computes the cipher of its network, because its rounds walk along the coordinates of a cycle. -/

noncomputable section
namespace QuantumIdealCipher
variable {n r : ℕ} {X V : Type}

/-- A block of one word. -/
def oneWord (n : ℕ) : Word n ≃+ (Fin 1 → Word n) := (AddEquiv.funUnique _ _).symm

/-- A block of two words. -/
def twoWords (n : ℕ) : Word n × Word n ≃+ (Fin 2 → Word n) := (LinearEquiv.finTwoArrow F2 _).symm.toAddEquiv

/-- A key that is all control data. -/
def noWords (K : Type) (n : ℕ) : K ≃ K × (Fin 0 → Word n) := (Equiv.prodUnique _ _).symm

/-- A fold that takes each `v i` to the next leads from the first to the last. -/
theorem foldl_finRange_eq : ∀ {r : ℕ} {f : X → Fin r → X} (v : ℕ → X), (∀ i, f (v i.val) i = v (i + 1)) →
    (List.finRange r).foldl f (v 0) = v r
  | 0, _, _, _ => rfl
  | r + 1, f, v, h => by
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    exact (congrArg (List.foldl _ · _) (h 0)).trans (foldl_finRange_eq (fun i => v (i + 1)) fun i => h i.succ)

theorem foldr_finRange_eq : ∀ {r : ℕ} {f : Fin r → X → X} (v : ℕ → X), (∀ i, f i (v (i.val + 1)) = v i) →
    (List.finRange r).foldr f (v r) = v 0
  | 0, _, _, _ => rfl
  | r + 1, f, v, h => by
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
    exact (congrArg (f 0) (foldr_finRange_eq (fun i => v (i + 1)) fun i => h i.succ)).trans (h 0)

/-- A round of a cycle, as a query to the round functions. -/
theorem Cycle.answer_side {net : Network} [AddCommGroup V] {F : Oracle net.roundShape V} (Z : Cycle F) (i : Fin net.r)
    (back : Bool) (key) :
    F.answer ⟨back, (i, Z.key), Sum.elim key fun _ => Z.side i (back && net.d = 1)⟩ 0 =
      Z.side i !(back && net.d = 1) := by
  have point : (Z.round i).point back = ⟨back, (i, Z.key), Sum.elim key fun _ => Z.side i (back && net.d = 1)⟩ :=
    Point.ext rfl rfl (funext fun | .inl a => a.elim0 | .inr _ => rfl)
  rw [← point, Oracle.answer_point (Z.round_mem i)]
  rfl

/-! ## Feistel -/

/-- Blocks have two words, and the key is control data. -/
@[reducible] def Network.feistel (r κ : ℕ) (h : 13 ≤ r) : Network :=
  { d := 2, r, Key := Word κ, d_eq := .inr rfl, enough := h }

namespace Feistel
variable (n κ : ℕ) (h : 13 ≤ r)

/-- A query to a round has only one word. -/
theorem only_word : ∀ a : Fin 0 ⊕ Fin 1, Sum.inr 0 = a
  | .inl a => a.elim0
  | .inr _ => congrArg _ (Subsingleton.elim _ _)

/-- The oracles for the rounds are the functions of a round number, a key and a word. -/
def equivFunctions : Oracle (Network.feistel r κ h).roundShape (Word n) ≃ (Fin r × Word κ × Word n → Word n) where
  toFun O z := O.answer ⟨false, (z.1, z.2.1), fun _ => z.2.2⟩ 0
  invFun F :=
    { answer z _ := F (z.tag.1, z.tag.2, z.word (.inr 0))
      consistent z back := by
        ext1
        simp [Point.entry, Entry.point, Entry.answer, Shape.asked, Shape.answered] }
  left_inv O := by
    refine Oracle.ext (funext₂ fun z l => ?_)
    obtain rfl : 0 = l := Subsingleton.elim (α := Fin 1) _ _
    have forwards : (z.entry (O.answer z)).point false = ⟨false, z.tag, fun _ => z.word (.inr 0)⟩ :=
      Point.ext rfl rfl (funext fun a => by simp [← only_word a, Point.entry, Entry.point, Shape.asked])
    show O.answer ⟨false, z.tag, fun _ => z.word (.inr 0)⟩ 0 = _
    rw [← forwards, O.consistent]
    simp [Point.entry, Entry.answer, Shape.answered]
  right_inv _ := rfl

/-- The round functions. They are only queried forwards. -/
def rounds :
    Interface (Network.feistel r κ h).roundShape n (fun tag => (false, tag)) (feistelNetwork r n κ).primitive where
  registers :=
    { toFun p := ((p.1.1, p.1.2.1), Sum.elim (fun _ => p.1.2.2) fun _ => p.2)
      invFun u := ((u.1.1, u.1.2, u.2 (.inl (.inr 0))), u.2 (.inr 0))
      left_inv _ := rfl
      right_inv u := by
        refine Prod.ext rfl (funext ?_)
        rintro (a | l)
        · exact congrArg (u.2 ∘ .inl) (only_word a)
        · exact congrArg (u.2 ∘ .inr) (Subsingleton.elim (α := Fin 1) _ _) }
  function O z := O.answer ⟨false, (z.1, z.2.1), fun _ => z.2.2⟩ 0
  law_eq φ := (ex_unif_equiv (equivFunctions n κ h) φ).symm
  reply O p := by
    refine Prod.ext rfl (funext ?_)
    rintro (a | l)
    · rfl
    · obtain rfl : 0 = l := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- The ideal cipher. -/
def cipher : Interface (Network.feistel r κ h).cipherShape n id (feistelNetwork r n κ).target :=
  .ofCipher rfl (noWords _ n) (twoWords n)

theorem builds (F) :
    (feistelNetwork r n κ).build ((rounds n κ h).function F) = (cipher n κ h).function F.cipher := by
  funext ⟨back, k, x⟩
  obtain ⟨Z, through⟩ := Cycle.exists_cipher_point F ⟨back, k, Sum.elim (noWords _ n k).2 (twoWords n x)⟩
  obtain rfl : Z.key = k := congrArg Point.tag through
  have input : (Z.x (if back then r else 0), Z.x ((if back then r else 0) + 1)) = x := by
    cases back <;> exact congrArg (fun z => (z.word (.inr 0), z.word (.inr 1))) through
  have output : (twoWords n).symm (Z.cipher.answer back) = (cipher n κ h).function F.cipher (back, Z.key, x) :=
    congrArg (twoWords n).symm ((Oracle.answer_point Z.cipher_mem back).symm.trans (congrArg _ through))
  have round (i : Fin r) : (rounds n κ h).function F (i, Z.key, Z.x (i + 1)) = Z.x i + Z.x (i + 2) :=
    (congrArg (F.answer ⟨false, (i, Z.key), ·⟩ 0) (Sum.elim_const_const (Z.x (i + 1))).symm).trans
      (Z.answer_side i false fun _ => Z.x (i + 1))
  rw [← output, ← input]
  cases back
  · refine (feistel_encrypt ..).trans (foldl_finRange_eq (fun i => (Z.x i, Z.x (i + 1))) fun i => ?_)
    simp only [round, add_add_cancel_left]
  · refine (feistel_decrypt ..).trans (foldr_finRange_eq (r := r) (fun i => (Z.x i, Z.x (i + 1))) fun i => ?_)
    simp only [round, sub_add_cancel_right, ZModModule.neg_eq_self]

/-- The Feistel network of the theorems. -/
@[reducible] def realization : (Network.feistel r κ h).Realization n :=
  ⟨feistelNetwork r n κ, _, rounds n κ h, cipher n κ h, builds n κ h⟩

end Feistel

/-! ## Even–Mansour -/

/-- Blocks have one word, and so has the key. -/
@[reducible] def Network.evenMansour (r : ℕ) (h : 9 ≤ r) : Network :=
  { d := 1, r, Key := Unit, d_eq := .inl rfl, enough := h }

namespace EvenMansour
variable (n : ℕ) (h : 9 ≤ r)

/-- The permutations of the rounds. -/
def rounds : Interface (Network.evenMansour r h).roundShape n id (withoutLastKey r n).primitive :=
  .ofCipher rfl ((Equiv.prodPUnit _).symm.trans (noWords _ n)) (oneWord n)

/-- The ideal cipher. -/
def cipher : Interface (Network.evenMansour r h).cipherShape n id (withoutLastKey r n).target :=
  .ofCipher rfl ((oneWord n).toEquiv.trans (Equiv.punitProd _).symm) (oneWord n)

theorem builds (F) : (withoutLastKey r n).build ((rounds n h).function F) = (cipher n h).function F.cipher := by
  funext ⟨back, k, x⟩
  obtain ⟨Z, through⟩ := Cycle.exists_cipher_point F ⟨back, (), Sum.elim (fun _ => k) fun _ => x⟩
  obtain rfl : Z.mask = k := congrArg (·.word (.inl (0 : Fin 1))) through
  have input : Z.x (if back then r else 0) = x := by cases back <;> exact congrArg (·.word (.inr 0)) through
  have output : (oneWord n).symm (Z.cipher.answer back) = (cipher n h).function F.cipher (back, Z.mask, x) :=
    congrArg (oneWord n).symm ((Oracle.answer_point Z.cipher_mem back).symm.trans (congrArg _ through))
  have forward (i : Fin r) : (rounds n h).function F (false, i, Z.x i + Z.mask) = Z.x (i + 1) := Z.answer_side i false _
  have backward (i : Fin r) : (rounds n h).function F (true, i, Z.x (i + 1)) = Z.x i + Z.mask := Z.answer_side i true _
  rw [← output, ← input]
  cases back
  · exact (add_add_cancel_right _ _).trans (foldl_finRange_eq Z.x forward)
  · show List.foldr _ (Z.x r + Z.mask - Z.mask) _ = Z.x 0
    rw [add_sub_cancel_right]
    exact foldr_finRange_eq Z.x fun i => by rw [backward, add_sub_cancel_right]

/-- The Even–Mansour cipher of the theorems, without its last key addition. -/
@[reducible] def realization : (Network.evenMansour r h).Realization n :=
  ⟨withoutLastKey r n, _, rounds n h, cipher n h, builds n h⟩

end EvenMansour
end QuantumIdealCipher
