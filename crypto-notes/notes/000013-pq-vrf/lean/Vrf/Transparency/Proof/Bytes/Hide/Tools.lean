import Vrf.Transparency.Proof.Bytes.Sound
import Vrf.Vole.Proof.Hide.Lazy
/-! # Answers that are longer than what is read of them -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Function
open Fintype (card)
open scoped ENNReal
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] {cap : ℕ}

theorem Even.card_fiber {f : α → β} (h : Even f) [Nonempty α] (b : β) : (card {a // f a = b} : ℝ) = card α / card β := by
  have := (h (· = b)).trans (frac_point b)
  rw [frac_eq_card, div_eq_iff (by exact_mod_cast Fintype.card_ne_zero), ← Fintype.card_subtype] at this
  rw [this]; ring
/-- An answer with the part b, and the rest from a. -/
def lift (f : α → β) (b : β) (a : α) : α :=
  if h : ∃ k, ∀ b, Nonempty ({a // f a = b} ≃ Fin k) then ((h.choose_spec b).some.symm ((h.choose_spec (f a)).some ⟨a, rfl⟩)).1 else a
theorem Even.fibers {f : α → β} (h : Even f) [Nonempty α] : ∃ k, ∀ b, Nonempty ({a // f a = b} ≃ Fin k) :=
  ⟨_, fun b => ⟨Fintype.equivFinOfCardEq (show _ = card {a // f a = f (Classical.arbitrary α)} by
    exact_mod_cast (h.card_fiber b).trans (h.card_fiber _).symm)⟩⟩
theorem Even.lift_part {f : α → β} (h : Even f) [Nonempty α] (b a) : f (lift f b a) = b := by
  rw [lift, dif_pos h.fibers]; exact Subtype.prop (p := fun a => f a = b) _
theorem Even.lift_lift {f : α → β} (h : Even f) [Nonempty α] (b a) : lift f (f a) (lift f b a) = a := by
  have key (b) (y : {a // f a = b}) : (h.fibers.choose_spec (f y.1)).some ⟨y.1, rfl⟩ = (h.fibers.choose_spec b).some y := by
    obtain ⟨y, rfl⟩ := y; rfl
  have e : lift f b a = ((h.fibers.choose_spec b).some.symm ((h.fibers.choose_spec (f a)).some ⟨a, rfl⟩)).1 := dif_pos h.fibers
  rw [e, lift, dif_pos h.fibers, key, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
/-- Uniform answers are uniform parts with uniform rests. -/
theorem mean_lift [Fintype ι] [DecidableEq ι] [Nonempty α] {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] {f : (i : ι) → α → B i}
    (h : ∀ i, Even (f i)) (φ : (ι → α) → ℝ≥0∞) : mean (unif (ι → α)) φ =
      mean (unif ((i : ι) → B i)) fun b => mean (unif (ι → α)) fun a => φ fun i => lift (f i) (b i) (a i) := by
  let e : ((i : ι) → B i) × (ι → α) → ((i : ι) → B i) × (ι → α) := fun y => (fun i => f i (y.2 i), fun i => lift (f i) (y.1 i) (y.2 i))
  have inv : Involutive e := fun y => Prod.ext (funext fun i => (h i).lift_part ..) (funext fun i => (h i).lift_lift ..)
  rw [← mean_unif_prod fun y : ((i : ι) → B i) × (ι → α) => φ (e y).2]
  refine .trans ?_ (mean_unif_equiv inv.toPerm fun y => φ y.2).symm
  rw [mean_unif_prod]; simp only [mean_const]
theorem mean_lift_one [Nonempty α] [Nonempty β] {f : α → β} (h : Even f) (φ : α → ℝ≥0∞) :
    mean (unif α) φ = mean (unif β) fun b => mean (unif α) fun a => φ (lift f b a) := by
  let e : β × α → β × α := fun y => (f y.2, lift f y.1 y.2)
  have inv : Involutive e := fun y => Prod.ext (h.lift_part ..) (h.lift_lift ..)
  rw [← mean_unif_prod fun y : β × α => φ (e y).2]
  refine .trans ?_ (mean_unif_equiv inv.toPerm fun y => φ y.2).symm
  rw [mean_unif_prod]; simp only [mean_const]
theorem Even.mean [Nonempty α] [Nonempty β] {f : α → β} (h : Even f) (φ : β → ℝ≥0∞) : mean (unif α) (fun a => φ (f a)) = mean (unif β) φ := by
  rw [mean_lift_one h]; simp only [h.lift_part, mean_const]
theorem Even.prod {δ : Type} [Fintype δ] {f : α → β} {g : γ → δ} (a : Even f) (b : Even g) : Even (Prod.map f g) := fun E => by
  rw [frac_prod, frac_prod]
  have (x : α) : frac (fun y => E (Prod.map f g (x, y))) = frac fun y => E (f x, y) := b fun y => E (f x, y)
  simp only [this]
  rw [← frac_prod fun y : α × δ => E (f y.1, y.2), ← frac_prod, frac_prod', frac_prod']
  exact Finset.expect_congr rfl fun y _ => a fun x => E (x, y)
theorem even_word (n : ℕ) : Even fun b : Bits (Fin n) => word n (numb Fin.val b) :=
  (Even.equiv (Equiv.ofBijective _ (even_all n)).symm).congr fun b => (Equiv.eq_symm_apply _).2 <| by
    simp only [Equiv.ofBijective_apply, word, Fin.val_ofNat, Nat.mod_eq_of_lt (numb_lt Fin.val_injective b Fin.is_lt)]
    exact bits_numb Fin.val_injective b
theorem word_numb (n a x : ℕ) : word n (numb Fin.val (bits (fun k : Fin n => a + k.val) x)) = word n (x / 2 ^ a) := by
  have : (bits (fun k : Fin n => a + k.val) x) = bits Fin.val (x / 2 ^ a) := funext fun k => by
    simp [bits, Math.bit, Nat.testBit_div_two_pow, add_comm]
  rw [this, numb_bits Fin.val_injective (fun i h => ⟨⟨i, h⟩, rfl⟩) Fin.is_lt]
  exact Fin.ext (Nat.mod_mod ..)
/-- The two children in an answer. -/
def kidsOf (v : Fin (2 ^ cap)) : Word 128 × Word 128 := (word 128 (v.val % 2 ^ 256), word 128 (v.val % 2 ^ 256 / 2 ^ 128))
theorem even_kids (hc : 256 ≤ cap) : Even (kidsOf (cap := cap)) := by
  refine (((even_word 128).prod (even_word 128)).comp ((Even.equiv (Equiv.sumArrowEquivProdArrow (Fin 128) (Fin 128) F2)).comp
    (even_bits (pos := Sum.elim (0 + ·.val) (128 + ·.val)) (n := cap) ?_ ?_))).congr fun v => Prod.ext ?_ ?_
  · rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;> first | (congr; exact Fin.ext (by omega)) | omega
  · rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
  · refine .trans ?_ (word_numb 128 0 v).symm
    exact Fin.ext (by simp only [kidsOf, word, Fin.val_ofNat]; omega)
  · refine .trans ?_ (word_numb 128 128 v).symm
    exact Fin.ext (by simp only [kidsOf, word, Fin.val_ofNat]; omega)
theorem maskNo_lt {T : Type} [Fintype T] {z : Size} (m : (shape T z).Mask) : maskNo m < masks z := by
  rcases m with (m | m) | m <;> simp only [maskNo, masks]
  · have : m.val < 8 := m.2; omega
  · have : m.val < 4 := m.2; omega
  · have := padNo_lt' m; omega
theorem read_at {β : Type} [Zero β] {n : ℕ} (x : Fin n → β) (i : Fin n) : read x i = x i := dif_pos i.2
namespace Item
variable (x : Item cap)
def hashOf (v : Fin (2 ^ cap)) : Bits x.S.Mask := bits maskNo (v.val % 2 ^ masks x.z)
theorem even_hash (hc : masks x.z ≤ cap) : Even x.hashOf :=
  (even_bits maskNo_inj fun m => (maskNo_lt m).trans_le hc).congr fun _ => bits_mod maskNo_lt _
theorem even_tape (hc : x.F.tape + 256 ≤ cap) (i : Fin 11) : Even (x.tapeOf i) := by
  have t (k : Fin (G.n i + 1)) : k.val < 11 := k.2.trans_eq (by rw [gn])
  have a (k : x.T) : x.F.at' k < x.F.ℓ := (x.F.wit k).2
  let pos : Fin 256 ⊕ x.T ⊕ x.S.Mask × Fin (G.n i + 1) → ℕ :=
    Sum.elim (0 + ·.val) (Sum.elim (256 + x.F.at' ·) fun y => 256 + x.F.ℓ + 11 * maskNo y.1 + y.2.val)
  have lt (k) : pos k < 256 + x.F.tape := by
    rcases k with k | k | ⟨m, k⟩ <;> simp only [pos, Sum.elim_inl, Sum.elim_inr, Form.tape]
    · omega
    · have := a k; omega
    · have := maskNo_lt m; have := t k; omega
  refine (((even_word 256).prod (.equiv (.prodCongr (.refl _) (Equiv.curry ..)))).comp ((Even.equiv ((Equiv.sumArrowEquivProdArrow ..).trans
    (.prodCongr (.refl _) (Equiv.sumArrowEquivProdArrow ..)))).comp (even_bits (pos := pos) (n := cap) ?_ fun k => (lt k).trans_le (by omega)))).congr
    fun v => Prod.ext ((tape_com i v).trans ((word_numb 256 0 v).trans (by simp)).symm) (Prod.ext (funext fun k => ?_) (funext₂ fun m k => ?_))
  · rintro (k | k | ⟨m, k⟩) (k' | k' | ⟨m', k'⟩) e <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] at e
    · congr; exact Fin.ext (by omega)
    · omega
    · omega
    · omega
    · rw [at_inj _ (Nat.add_left_cancel e)]
    · have := a k; omega
    · omega
    · have := a k'; omega
    · have := t k; have := t k'
      rw [maskNo_inj (show maskNo m = maskNo m' by omega), show k = k' from Fin.ext (by omega)]
  · exact bit_mod (lt (.inr (.inl k)))
  · exact bit_mod (lt (.inr (.inr (m, k))))
/-- The salt, the root and the spare coins. -/
def coinsOf (c : Fin 2048 → Word 128) : Word 128 × Word 128 × (x.S.Mask → Bits x.S.Spare) :=
  (read c 0, read c 1, fun m => bits (121 + ·.val) (read c (2 + maskNo m) : Word 128))
theorem even_coins (h : masks x.z ≤ 1476) : Even x.coinsOf := by
  have lt (m : x.S.Mask) : 2 + maskNo m < 2048 := by have := maskNo_lt m; omega
  let e : Unit ⊕ Unit ⊕ x.S.Mask → Fin 2048 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun m => ⟨2 + maskNo m, lt m⟩)
  have sp : Even fun w : Word 128 => (bits (121 + ·.val) w : Bits x.S.Spare) :=
    even_bits (fun _ _ e => Fin.ext (Nat.add_left_cancel e)) fun k => by have : k.val < 7 := k.2; omega
  refine (((Even.equiv (Equiv.funUnique Unit _)).prod ((Even.equiv (Equiv.funUnique Unit _)).prod sp.pi)).comp
    ((Even.equiv ((Equiv.sumArrowEquivProdArrow ..).trans (.prodCongr (.refl _) (Equiv.sumArrowEquivProdArrow ..)))).comp
      (Even.pick (e := e) ?_))).congr fun c => Prod.ext (read_at c 0) (Prod.ext (read_at c 1) (funext fun m => ?_))
  · rintro (_ | _ | m) (_ | _ | m') h <;> first | rfl | (have := congrArg Fin.val h; simp [e] at this; first | done | omega | rw [maskNo_inj this])
  · exact congrArg (fun w : Word 128 => (bits (121 + ·.val) w : Bits x.S.Spare)) (dif_pos (lt m))
end Item
end Vrf.Transparency.Bytes
