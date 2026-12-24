import Vrf.Vole.AesHide.Proof.Good
/-! # Blocks that give the hidden values -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
variable {P : Params}

theorem card_Blk : card Blk = 2 ^ 128 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem card_Dg : card Dg = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem blk_add_self (x : Blk) : x + x = 0 := funext fun _ => CharTwo.add_self_eq_zero _
theorem mno_lt (m : P.S.Mask) : mno P m < P.dm + 4 := by
  rcases m with (k | r) | a
  · have := k.2; simp only [mno]; omega
  · have : r.val < 4 := r.2; simp only [mno]; omega
  · exact a.elim
theorem mno_inj : Injective (mno P) := by
  rintro ((k | r) | a) ((k' | r') | a') h <;> simp only [mno] at h
  · have : k.val < P.dm := k.2; have : k'.val < P.dm := k'.2; congr 2; ext; omega
  · have : k.val < P.dm := k.2; omega
  · exact a'.elim
  · have : k'.val < P.dm := k'.2; omega
  · congr 2; ext; omega
  · exact a'.elim
  all_goals exact a.elim

theorem tape_add (i) (z z' : Fin (blocks P i + 1) → Blk) : tape P i (z + z') = tape P i z + tape P i z' := by
  have b (k : ℕ) : (if h : k / 128 < blocks P i then ((z + z') (Fin.succ ⟨_, h⟩) + (z + z') 0) ⟨k % 128, Nat.mod_lt _ (by omega)⟩ else 0)
      = (if h : k / 128 < blocks P i then (z (Fin.succ ⟨_, h⟩) + z 0) ⟨k % 128, Nat.mod_lt _ (by omega)⟩ else 0) +
        (if h : k / 128 < blocks P i then (z' (Fin.succ ⟨_, h⟩) + z' 0) ⟨k % 128, Nat.mod_lt _ (by omega)⟩ else 0 : F2) := by
    split
    · simp only [Pi.add_apply]; ring
    · simp
  exact Prod.ext (funext fun _ => b _) (Prod.ext (funext fun _ => b _) (funext fun _ => funext fun _ => b _))
theorem squeeze_add (r r' : Rest P) : squeeze P (r + r') = squeeze P r + squeeze P r' := by
  refine Prod.ext (funext fun i => tape_add i (fun n => r.2.1 ⟨i, n⟩) fun n => r'.2.1 ⟨i, n⟩) (Prod.ext rfl (funext fun e => funext fun m => ?_))
  show (if h : mno P m < 128 then _ else 0) = (if h : mno P m < 128 then _ else 0) + (if h : mno P m < 128 then _ else 0 : F2)
  split
  · simp only [Prod.snd_add, Pi.add_apply]; ring
  · simp

theorem tape_onto (i) : Surjective (tape P i) := by
  rintro ⟨com, tail, res⟩
  have : Nonempty P.S.Mask := ⟨.inl (.inr (0 : Fin 4))⟩
  let n := P.G.n i + 1
  let bits (k : ℕ) : F2 := if h : k < P.c then com ⟨k, h⟩ else if h : k - P.c < P.tl then tail ⟨_, h⟩ else
    res (invFun (mno P) ((k - P.c - P.tl) / n)) ⟨(k - P.c - P.tl) % n, Nat.mod_lt _ (Nat.succ_pos _)⟩
  let z : Fin (blocks P i + 1) → Blk := Fin.cons 0 fun j b => bits (128 * j.val + b.val)
  have b (k : ℕ) (hk : k < P.c + P.tl + (P.dm + 4) * n) :
      (if h : k / 128 < blocks P i then (z (Fin.succ ⟨_, h⟩) + z 0) ⟨k % 128, Nat.mod_lt _ (by omega)⟩ else 0) = bits k := by
    rw [dif_pos (by unfold blocks; change _ < (P.c + P.tl + (P.dm + 4) * n + 127) / 128; omega)]
    simp only [z, Fin.cons_succ, Fin.cons_zero, add_zero, Nat.div_add_mod]
  refine ⟨z, Prod.ext (funext fun k => (b _ ?_).trans ?_) (Prod.ext (funext fun k => (b _ ?_).trans ?_)
    (funext fun m => funext fun t => (b _ ?_).trans ?_))⟩
  · have : k.val < P.c := k.2; omega
  · exact dif_pos k.2
  · have : k.val < P.tl := k.2; omega
  · have : k.val < P.tl := k.2
    simp only [bits]; rw [dif_neg (by omega), dif_pos (by omega)]; congr 2; omega
  · have h := Nat.mul_le_mul_right n (mno_lt m); have : t.val < n := t.2
    rw [Nat.succ_mul] at h; change _ + mno P m * n + _ < _; omega
  · have ht : t.val < n := t.2
    have e : P.c + P.tl + mno P m * (P.G.n i + 1) + t.val - P.c - P.tl = t.val + mno P m * n := by simp only [n]; omega
    simp only [bits]; rw [dif_neg (by omega), dif_neg (by omega)]
    have d : (t.val + mno P m * n) / n = mno P m := by
      rw [Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt ht, zero_add]
    simp only [e, d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht, leftInverse_invFun mno_inj m]
theorem squeeze_onto (ok : P.Ok) : Surjective (squeeze P) := by
  rintro ⟨t, x, y⟩
  have lt (m) : mno P m < 128 := (mno_lt m).trans_le ok.masks
  let f : P.S.Mask → Fin 128 := fun m => ⟨_, lt m⟩
  have hf : Injective f := fun a b h => mno_inj (congrArg Fin.val h)
  refine ⟨(fun m => extend P.sno (x m) 0, fun p => (tape_onto p.1 (t p.1)).choose p.2,
    fun e => if e.2 = 0 then extend f (y e.1) 0 else 0), Prod.ext (funext fun i => (tape_onto i (t i)).choose_spec)
    (Prod.ext (funext fun m => funext fun s => ok.sno.extend_apply ..) (funext fun e => funext fun m => ?_))⟩
  refine (dif_pos (lt m)).trans ?_
  simpa using hf.extend_apply (y e) 0 m

theorem unseen_add_self (X : P.S.Unseen) : X + X = 0 :=
  Prod.ext (funext fun _ => Prod.ext (funext fun _ => CharTwo.add_self_eq_zero _) (Prod.ext
    (funext fun _ => CharTwo.add_self_eq_zero _) (funext fun _ => funext fun _ => CharTwo.add_self_eq_zero _)))
    (Prod.ext (funext fun _ => funext fun _ => CharTwo.add_self_eq_zero _) (funext fun _ => funext fun _ => CharTwo.add_self_eq_zero _))
theorem rest_add_self (r : Rest P) : r + r = 0 :=
  Prod.ext (funext fun _ => blk_add_self _) (Prod.ext (funext fun _ => blk_add_self _) (funext fun _ => blk_add_self _))
theorem squeeze_fill (ok : P.Ok) (X : P.S.Unseen) (r : Rest P) : squeeze P (fill X r) = X := by
  rw [fill, squeeze_add, rightInverse_invFun (squeeze_onto ok), add_left_comm, unseen_add_self, add_zero]
theorem mean_swap {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (s : β → α) (φ : α → β → β)
    (h : ∀ a b, s (φ a b) = a) (h' : ∀ a b, φ (s b) (φ a b) = b) (f : β → ℝ≥0∞) :
    (mean (unif α) fun a => mean (unif β) fun b => f (φ a b)) = mean (unif β) f := by
  have e : Involutive fun y : α × β => (s y.2, φ y.1 y.2) := fun y => Prod.ext (h ..) (h' ..)
  have := mean_unif_equiv e.toPerm fun y => f y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.trans (mean_const (unif α) (mean (unif β) f))
/-- Uniform hidden values, filled with uniform blocks, give uniform blocks. -/
theorem mean_fill (ok : P.Ok) (f : Rest P → ℝ≥0∞) :
    (mean (unif P.S.Unseen) fun X => mean (unif (Rest P)) fun r => f (fill X r)) = mean (unif (Rest P)) f :=
  mean_swap (squeeze P) fill (squeeze_fill ok) (fun X r => by
    show fill X r + invFun (squeeze P) (squeeze P r + squeeze P (fill X r)) = r
    rw [squeeze_fill ok, fill, add_comm X, add_assoc, rest_add_self, add_zero]) f

/-- A value that a shift of the draw moves by any block takes each block with chance 2^-128. -/
theorem mean_shift {α : Type} [Fintype α] [Nonempty α] (f : α → Blk) (τ : Blk → α ≃ α) (h : ∀ t a, f (τ t a) = f a + t) (y : Blk) :
    mean (unif α) (fun a => ind (f a = y)) ≤ 1 / 2 ^ 128 := by
  have e (t) : mean (unif α) (fun a => ind (f a = y)) = mean (unif α) fun a => ind (t ∈ ({f a + y} : Set Blk)) := by
    rw [← mean_unif_equiv (τ t)]
    refine mean_congr _ fun a _ => ind_congr ?_
    rw [h, Set.mem_singleton_iff]
    constructor
    · rintro rfl; rw [← add_assoc, blk_add_self, zero_add]
    · rintro rfl; rw [← add_assoc, blk_add_self, zero_add]
  calc _ = mean (unif Blk) fun t => mean (unif α) fun a => ind (t ∈ ({f a + y} : Set Blk)) :=
        (mean_const (unif Blk) _).symm.trans (mean_congr _ fun t _ => e t)
    _ ≤ _ := by
      rw [mean_comm]
      refine mean_le _ fun a _ => (mean_unif_set _ 1 (by simp)).trans_eq ?_
      rw [card_Blk]; norm_num
/-- The block of a hidden leaf or label. -/
def Rest.at (r : Rest P) : Block P ⊕ P.G.E × Fin 2 → Blk := Sum.elim r.2.1 r.2.2
theorem fill_block (X : P.S.Unseen) (j : Block P ⊕ P.G.E × Fin 2) (y : Blk) :
    mean (unif (Rest P)) (fun r => ind ((fill X r).at j = y)) ≤ 1 / 2 ^ 128 := by
  let κ (t : Blk) : Rest P := (0, fun _ => t, fun _ => t)
  have k (t) : squeeze P (κ t) = 0 := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun e => funext fun m => ?_))
    · simp only [squeeze, tape, κ, blk_add_self, Pi.zero_apply, dite_eq_ite, ite_self]; rfl
    · simp only [squeeze, κ, blk_add_self, Pi.zero_apply, dite_eq_ite, ite_self]; rfl
  refine mean_shift (fun r => (fill X r).at j) (fun t => Equiv.addRight (κ t)) (fun t r => ?_) y
  simp only [Equiv.coe_addRight, fill, squeeze_add, k, add_zero]
  rw [add_right_comm]
  cases j <;> rfl
end Vrf.Vole.Cipher
