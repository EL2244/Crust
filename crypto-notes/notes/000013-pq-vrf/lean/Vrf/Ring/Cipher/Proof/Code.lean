import Vrf.Ring.Cipher.Statement.Hide
import Vrf.Ring.Quantum.Proof.Stuck
import Common.Tools.Mean
/-! # The code's blocks -/
noncomputable section
namespace Vrf.Ring.Code.Counting
open Classical Common Function Vrf.Vole Vrf.Math Fintype
theorem card_bv (n : ℕ) : card (BitVec n) = 2 ^ n := (card_congr (BitVec.equivFin (m := n)).toEquiv).trans (card_fin _)
def bitsOf (n : ℕ) : BitVec n ≃ (Fin n → Bool) := .ofBijective (fun x i => x.getLsbD i) ((bijective_iff_injective_and_card _).2
  ⟨fun _ _ e => BitVec.eq_of_getLsbD_eq fun i h => congrFun e ⟨i, h⟩, by simp [card_bv]⟩)
def appended (m n : ℕ) : BitVec m × BitVec n ≃ BitVec (m + n) := .ofBijective (fun x => x.1 ++ x.2) ((bijective_iff_injective_and_card _).2
  ⟨fun x y e => Prod.ext (BitVec.eq_of_getLsbD_eq fun i _ => by simpa [BitVec.getLsbD_append] using congrArg (·.getLsbD (i + n)) e)
    (BitVec.eq_of_getLsbD_eq fun i h => by simpa [BitVec.getLsbD_append, h] using congrArg (·.getLsbD i) e), by simp [card_bv, pow_add]⟩)
def bitF2 : Bool ≃ ZMod 2 := ⟨fun b => if b then 1 else 0, fun x => decide (x = 1), by decide, by decide⟩
theorem joined_bit {n} (y : Fin n → BitVec 128) (i : Fin n) {j} (h : j < 128) : (joined y).testBit (128 * i + j) = (y i).getLsbD j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have : joined y = 2 ^ 128 * joined (Fin.tail y) + (y 0).toNat := by
      simp only [joined, Fin.sum_univ_succ, Nat.shiftLeft_eq, Finset.mul_sum, Fin.val_zero, Fin.val_succ, Fin.tail, mul_add, pow_add]
      rw [add_comm]; congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · simp
    rw [this, Nat.testBit_two_pow_mul_add _ (y 0).isLt]
    induction i using Fin.cases with
    | zero => rw [if_pos (by simpa using h)]; simp [BitVec.getLsbD]
    | succ i => rw [if_neg (by simp; omega), Fin.val_succ, show 128 * (i.val + 1) + j - 128 = 128 * i + j by omega, ih]; rfl
theorem wire_s (p : Σ a, Fin (c10 a)) : 1184 ≤ wire (.s p) ∧ wire (.s p) < 1195 := by revert p; decide
theorem wire_lt (w : Wire c10) : wire w < 1195 := by
  rcases w with j | j | j | j | ⟨g, i, j⟩ | p
  case s => exact (wire_s p).2
  case k3 => simp only [wire]; omega
  all_goals have := j.val_lt; simp only [wire]; omega
theorem wire_inj : Injective wire := by
  have inj := ZMod.val_injective 64
  have sel : ∀ p q : Σ a, Fin (c10 a), wire (.s p) = wire (.s q) → p = q := by decide
  rintro (j | j | j | j | ⟨g, i, j⟩ | j) (j' | j' | j' | j' | ⟨g', i', j'⟩ | j') h
  case s.s => rw [sel _ _ h]
  all_goals (try have := (wire_s j).1) <;> (try have := (wire_s j').1) <;> (try generalize wire (.s _) = n at *) <;> (try simp only [wire] at h) <;>
    (try have := ZMod.val_lt j) <;> (try have := ZMod.val_lt j') <;> (try omega)
  · rw [inj h]
  · rw [inj (show j.val = j'.val by omega)]
  · rw [show j = j' by omega]
  · rw [inj (show j.val = j'.val by omega)]
  · rw [inj (show j.val = j'.val by omega), show g = g' by omega, show i = i' by omega]
abbrev Mk := (Fin 8 ⊕ Fin 4) ⊕ Empty
def mk : Mk → ℕ | .inl (.inl k) => k | .inl (.inr r) => 8 + r
theorem mask_ok : ∀ m m' : Mk, mk m < 12 ∧ (mk m = mk m' → m = m') := by decide
theorem mask_eq (m : Mk) : mask m = mk m := by rcases m with (_ | _) | a; exacts [rfl, rfl, a.elim]
abbrev Bit := Fin 256 ⊕ Wire c10 ⊕ Mk × Fin 11
def pos : Bit → ℕ | .inl k => k | .inr (.inl w) => 256 + wire w | .inr (.inr m) => 256 + (1195 + 11 * mk m.1 + m.2)
theorem pos_lt (b : Bit) : pos b < 1664 := by
  rcases b with k | w | ⟨m, t⟩ <;> simp only [pos]
  · omega
  · have := wire_lt w; omega
  · have := (mask_ok m m).1; omega
theorem pos_inj : Injective pos := by
  rintro (k | w | ⟨m, t⟩) (k' | w' | ⟨m', t'⟩) h <;> simp only [pos] at h <;> (try have := wire_lt w) <;> (try have := wire_lt w') <;> (try omega)
  · rw [Fin.ext h]
  · rw [wire_inj (show wire w = wire w' by omega)]
  · rw [(mask_ok m m').2 (by omega), show t = t' by omega]
theorem map_even {A T I J : Type} {_ : Fintype A} [Nonempty A] {_ : Fintype T} [Nonempty T] [Fintype I] [Fintype J] (e₁ : A ≃ (J → Bool))
    (e₂ : (I → Bool) ≃ T) {f : I → J} (hf : Injective f) {c : A → T} (h : ∀ y, c y = e₂ (e₁ y ∘ f)) : (unif A).map c = unif T := by
  let e : (J → Bool) ≃ (I → Bool) × ({i // i ∉ Set.range f} → Bool) := (Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) _).trans
    (.prodCongr (Equiv.arrowCongr (Equiv.ofInjective f hf).symm (.refl _)) (.refl _))
  refine ext_mean fun φ => ?_
  rw [mean_map, funext h, ← mean_unif_congr e₂ φ]
  exact (mean_unif_congr (e₁.trans e) fun b => φ (e₂ b.1)).trans ((mean_unif_prod _).trans (by simp only [mean_const]))
theorem even (s X M) (i) : (unif _).map ((aes s X M).cut i) = unif _ := by
  let e₁ : (Fin 13 → BitVec 128) ≃ (Fin 13 × Fin 128 → Bool) := (Equiv.piCongrRight fun _ => bitsOf 128).trans (Equiv.curry ..).symm
  let e₂ : (Bit → Bool) ≃ ((salted s).whole X M).S.Tape i := (Equiv.sumArrowEquivProdArrow ..).trans (.prodCongr (bitsOf 256).symm
    ((Equiv.sumArrowEquivProdArrow ..).trans (.prodCongr (.arrowCongr (.refl _) bitF2)
      ((Equiv.curry ..).trans (.arrowCongr (.refl _) (.arrowCongr (.refl _) bitF2))))))
  let f (b : Bit) : Fin 13 × Fin 128 := (⟨pos b / 128, by have := pos_lt b; omega⟩, ⟨pos b % 128, by omega⟩)
  have hf : Injective f := fun b b' e => pos_inj (by simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e; omega)
  have key (y : Fin 13 → BitVec 128) (b) : (joined y).testBit (pos b) = e₁ y (f b) := by
    rw [← Nat.div_add_mod (pos b) 128]; exact joined_bit y (f b).1 (f b).2.2
  have (y : Fin 13 → BitVec 128) : (aes s X M).cut i y = e₂ (e₁ y ∘ f) := by
    refine Prod.ext ((bitsOf 256).eq_symm_apply.2 (funext fun k => ?_)) (Prod.ext (funext fun w => ?_) (funext₂ fun m t => ?_))
    · refine Eq.trans ?_ (key y (.inl k)); simp [bitsOf, aes, word, pos, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
    · exact congrArg bitF2 (key y (.inr (.inl w)))
    · exact (congrArg (fun n => bit (joined y) (256 + (1195 + 11 * n + t))) (mask_eq m)).trans (congrArg bitF2 (key y (.inr (.inr (m, t)))))
  exact map_even e₁ e₂ hf this
theorem node_lt {p q : ℕ} (h : q ∈ (heap p).nodes) : q < 22528 := by
  fun_induction heap p with
  | case1 p c a b =>
    simp only [Tr.nodes, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    exacts [c.2, a h, b h]
  | case2 => cases h
/-- The block with the part (h, l) and the counter (m, w). -/
def lay (h : BitVec 48) (m : BitVec 16) (l : BitVec 60) (w : BitVec 4) : BitVec 128 := (h ++ m ++ l ++ w : BitVec (48 + 16 + 60 + 4))
theorem input_lay (A : BitVec 128) (h m l w) {p i : ℕ} (hp : p < 2 ^ 16) (hi : i < 2 ^ 4) :
    input (A ++ lay h m l w : BitVec (128 + 128)) p i = lay h (m ^^^ .ofNat 16 p) l (w ^^^ .ofNat 4 i) := by
  have a : BitVec.ofNat 128 (p <<< 64) = lay 0 (.ofNat 16 p) 0 0 := BitVec.eq_of_toNat_eq (by
    simp only [lay, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.shiftLeft_eq]; simp; omega)
  have b : BitVec.ofNat 128 i = lay 0 0 0 (.ofNat 4 i) := BitVec.eq_of_toNat_eq (by
    simp only [lay, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.shiftLeft_eq]; simp; omega)
  rw [input, a, b, show BitVec.setWidth 128 (A ++ lay h m l w : BitVec (128 + 128)) = lay h m l w from BitVec.setWidth_append_eq_right]
  have x (h m l w h' m' l' w') : lay h m l w ^^^ lay h' m' l' w' = lay (h ^^^ h') (m ^^^ m') (l ^^^ l') (w ^^^ w') :=
    BitVec.xor_append.trans (congrArg (· ++ _) (BitVec.xor_append.trans (congrArg (· ++ _) BitVec.xor_append)))
  simp only [x]; simp
def layEquiv : BitVec 108 × BitVec 16 × BitVec 4 ≃ BitVec 128 :=
  ((appended 48 60).symm.prodCongr (.refl _)).trans (.trans ⟨fun x => (((x.1.1, x.2.1), x.1.2), x.2.2), fun x => ((x.1.1.1, x.1.2), x.1.1.2, x.2),
    fun _ => rfl, fun _ => rfl⟩ ((((appended 48 16).prodCongr (.refl _)).trans (appended 64 60)).prodCongr (.refl _) |>.trans (appended 124 4)))
def parts : BitVec 256 ≃ BitVec 108 × BitVec 128 × BitVec 16 × BitVec 4 := (appended 128 128).symm.trans (((Equiv.refl _).prodCongr layEquiv.symm).trans
  ⟨fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.1, x.2.2), fun _ => rfl, fun _ => rfl⟩)
section
variable {N : List ℕ} (nd : ∀ p ∈ N, p < 22528)
def place : {p // p ∈ N} × Fin 2 ⊕ Leaf × Fin 13 → ℕ × ℕ := Sum.elim (fun x => (x.1, x.2)) fun x => (spotOf x.1, x.2)
include nd
theorem place_lt (x) : (place (N := N) x).1 < 2 ^ 16 ∧ (place x).2 < 2 ^ 4 := by
  rcases x with ⟨p, b⟩ | ⟨x, n⟩
  · have := nd _ p.2; exact ⟨by simp only [place, Sum.elim_inl]; omega, by simp only [place, Sum.elim_inl]; omega⟩
  · have := spotOf_bounds x; exact ⟨by simp only [place, Sum.elim_inr]; omega, by simp only [place, Sum.elim_inr]; omega⟩
theorem place_inj : Injective (place (N := N)) := by
  rintro (⟨p, b⟩ | ⟨x, n⟩) (⟨p', b'⟩ | ⟨x', n'⟩) e <;> simp only [place, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e
  · rw [Subtype.ext e.1, Fin.ext e.2]
  · have := nd _ p.2; have := spotOf_bounds x'; omega
  · have := nd _ p'.2; have := spotOf_bounds x; omega
  · rw [← leafAt_spotOf x, e.1, leafAt_spotOf, Fin.ext e.2]
/-- The counters, moved by 20 bits of the salt. -/
def moved (ρ : BitVec 128 × BitVec 16 × BitVec 4) : {p // p ∈ N} × Fin 2 ⊕ Leaf × Fin 13 ↪ BitVec 16 × BitVec 4 :=
  ⟨fun x => (ρ.2.1 ^^^ .ofNat 16 (place x).1, ρ.2.2 ^^^ .ofNat 4 (place x).2), fun x y e => place_inj nd (by
    simp only [Prod.mk.injEq, BitVec.xor_right_inj] at e
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (place_lt nd _).1, Nat.mod_eq_of_lt (place_lt nd _).2] at e
    exact Prod.ext e.1 e.2)⟩
theorem input_eq (σ x) : input σ (place x).1 (place x).2 = layEquiv ((parts σ).1, moved nd (parts σ).2 x) := by
  obtain ⟨⟨b, A, m, w⟩, rfl⟩ := parts.symm.surjective σ
  rw [parts.apply_symm_apply]
  exact input_lay A _ m _ w (place_lt nd x).1 (place_lt nd x).2
end
theorem nodes_lt : ∀ p ∈ (heap 2).nodes ++ (heap 3).nodes, p < 22528 := fun _ h => (List.mem_append.1 h).elim node_lt node_lt
theorem codeCounts : CodeCounts := fun s X M => ⟨even s X M, _, _, parts, layEquiv.toEmbedding, moved nodes_lt,
  fun σ => ⟨fun p b => input_eq nodes_lt σ (.inl (p, b)), fun x n => input_eq nodes_lt σ (.inr (x, n))⟩⟩
theorem card_leaf : card Leaf = 22528 := by simp [card_sigma, card_fun, ZMod.card]
theorem sizes (s X M) : (aes s X M).hidden = 377 ∧ (aes s X M).blocks = 337920 :=
  ⟨rfl, by
    have : card (salted s).Leaf = 22528 := (@card_congr _ Leaf (_) _ (.refl _)).trans card_leaf
    rw [Setup.Aes.blocks, this, show (aes s X M).nb = 11 from rfl]⟩
theorem err_le (s X M) (W : ℝ) (hW : 0 ≤ W) {n : ℕ} (l : n ≤ 2 ^ 64) : (aes s X M).load (2 ^ 108) 3 ≤ 7 / 2 ^ 128 ∧
    (aes s X M).hideErr (2 ^ 108) 3 W n ≤ 27 / 10 * √(W / 2 ^ 128) + n * (2200000 / 2 ^ 128) + 1 / 2 ^ 67 + 2 * prefixes (2 ^ s) W n := by
  have k (m : ℕ) : (card (BitVec m) : ℝ) = 2 ^ m := by rw [card_bv]; simp
  have r (a b : ℝ) (c : ℝ) (hc : 0 ≤ c) (h : a ≤ c ^ 2 * b) : √a ≤ c * √b := by
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt h
  have st : (salted s).stuck X M ≤ 1 / 2 ^ 128 :=
    (never_le _ X M rfl rfl rfl shortShare.1 shortShare.2).trans (by gcongr <;> norm_num)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n1 : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast l
  have c1 : ((377 * n).choose 4 : ℝ) ≤ (2 ^ 73) ^ 4 := by
    exact_mod_cast (Nat.choose_le_pow _ 4).trans (Nat.pow_le_pow_left (by omega) 4)
  have c2 : (n.choose 4 : ℝ) ≤ (2 ^ 64) ^ 4 := by exact_mod_cast (Nat.choose_le_pow _ 4).trans (Nat.pow_le_pow_left l 4)
  have m := mul_le_mul_of_nonneg_left n1 hW
  have a := r (W * ((2 * 3 + 377 * 3 * 2 ^ 108 / 2 ^ 128) / 2 ^ 128)) (W / 2 ^ 128) (53 / 20) (by norm_num) (by linarith)
  have b := r (W * (n / 2 ^ 256)) (W / 2 ^ 128) (1 / 2 ^ 32) (by norm_num) (by rw [← mul_div_assoc]; linarith)
  have c : (n : ℝ) ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ n0 n1 2
  have d := mul_le_mul_of_nonneg_left st n0
  have := Real.sqrt_nonneg (W / 2 ^ 128)
  simp only [Setup.Aes.hideErr, Setup.Aes.clash, Setup.Aes.load, Setup.renewing, (sizes s X M).1, (sizes s X M).2,
    show (card (salted s).Seed : ℝ) = _ from k 128, show (card (salted s).z.Sent : ℝ) = _ from k s,
    show (card (salted s).z.Salt : ℝ) = _ from k 256, show (card (salted s).z.D : ℝ) = _ from k 256]
  generalize prefixes (2 ^ s) W n = p
  simp only [prefixes]
  push_cast
  exact ⟨by norm_num, by linarith⟩
theorem figure : CodeHideFigure := fun X M W hW => by
  refine ⟨(err_le 192 X M W hW (Nat.zero_le _)).1, fun n l => (err_le _ X M W hW l).2.trans ?_, fun n l => (err_le _ X M W hW (by omega)).2.trans ?_⟩ <;>
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg <;> have := Real.sqrt_nonneg (W / 2 ^ 128) <;> rw [prefixes]
  · have n1 : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast l
    have a : √(W * (n / 2 ^ 192)) ≤ √(W / 2 ^ 128) := Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left n1 hW; rw [← mul_div_assoc]; linarith)
    have c : (n : ℝ) ^ 2 ≤ (2 ^ 64) ^ 2 := pow_le_pow_left₀ n0 n1 2
    linarith
  · have n1 : (n : ℝ) ≤ 2 ^ 32 := by exact_mod_cast l
    have c : (n : ℝ) ^ 2 ≤ (2 ^ 32) ^ 2 := pow_le_pow_left₀ n0 n1 2
    rw [show W * (n / 2 ^ 128) = n * (W / 2 ^ 128) by ring, Real.sqrt_mul n0]
    linarith
end Vrf.Ring.Code.Counting
