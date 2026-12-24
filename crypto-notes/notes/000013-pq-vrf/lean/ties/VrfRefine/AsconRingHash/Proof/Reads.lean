import VrfRefine.AsconRingHash.Proof.Distinct
import VrfRefine.AsconRingHash.Proof.Joins
/-! # Each answer is a list of bits that serve once -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
variable {A A' ι : Type} {a b c : ℕ}
/-- r reads, one to one, bits at distinct places from a up to b. -/
def Picks (r : ℕ → A) (a b : ℕ) : Prop := ∃ (B : Type) (p : B → ℕ) (e : (B → Bool) ≃ A), Function.Injective p ∧
  (∀ i, a ≤ p i ∧ p i < b) ∧ ∀ n, r n = e fun i => n.testBit (p i)
theorem Picks.map {r : ℕ → A} (h : Picks r a b) (e : A ≃ A') : Picks (fun n => e (r n)) a b :=
  let ⟨B, p, e', hp, hb, h⟩ := h; ⟨B, p, e'.trans e, hp, hb, fun n => congrArg e (h n)⟩
theorem Picks.prod {r : ℕ → A} {r' : ℕ → A'} (h : Picks r a b) (h' : Picks r' b c) (hab : a ≤ b) (hbc : b ≤ c) :
    Picks (fun n => (r n, r' n)) a c := by
  obtain ⟨B, p, e, hp, hb, h⟩ := h
  obtain ⟨B', p', e', hp', hb', h'⟩ := h'
  refine ⟨B ⊕ B', Sum.elim p p', (Equiv.sumArrowEquivProdArrow ..).trans (e.prodCongr e'),
    hp.sumElim hp' fun i j => ((hb i).2.trans_le (hb' j).1).ne, ?_, fun n => Prod.ext (h n) (h' n)⟩
  rintro (i | i)
  exacts [⟨(hb i).1, (hb i).2.trans_le hbc⟩, ⟨hab.trans (hb' i).1, (hb' i).2⟩]
theorem Picks.rows {r : ι → ℕ → A} {w k} {q : ι → ℕ} (hq : Function.Injective q) (hk : ∀ i, q i < k)
    (h : ∀ i, Picks (r i) (w * q i) (w * q i + w)) : Picks (fun n i => r i n) 0 (w * k) := by
  choose B p e hp hb h using h
  refine ⟨Σ i, B i, fun x => p x.1 x.2, (Equiv.piCurry fun _ _ => Bool).trans (.piCongrRight e), ?_,
    fun x => ⟨Nat.zero_le _, (hb _ _).2.trans_le (Nat.mul_le_mul_left w (hk x.1))⟩, fun n => funext fun i => h i n⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ (e : p i x = p j y)
  have := hb i x; have := hb j y
  obtain rfl := hq (radix (n := w) (a := q i) (a' := q j) (b := p i x - w * q i) (b' := p j y - w * q j) (by omega) (by omega) (by omega)).1
  rw [hp i e]
def boolBit : Bool ≃ ZMod 2 := ⟨fun x => if x then 1 else 0, fun x => decide (x = 1), by decide, by decide⟩
theorem picks_bits {p : ι → ℕ} (hp : Function.Injective p) (h : ∀ i, a ≤ p i ∧ p i < b) : Picks (fun n i => bit n (p i)) a b :=
  ⟨ι, p, .piCongrRight fun _ => boolBit, hp, h, fun _ => rfl⟩
def bitsWord (k : ℕ) : (Fin k → Bool) ≃ BitVec k where
  toFun f := .ofNat k (Nat.ofBits f)
  invFun x i := x.getLsbD i
  left_inv f := funext fun i => by dsimp only; rw [BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ i.2]; simp
  right_inv x := BitVec.eq_of_getLsbD_eq fun i h => by rw [BitVec.getLsbD_ofNat, Nat.testBit_ofBits_lt _ _ h]; simp [h]
theorem picks_word (a k : ℕ) : Picks (word · a k) a (a + k) :=
  ⟨Fin k, (a + ·), bitsWord k, fun _ _ h => Fin.ext (Nat.add_left_cancel h), fun i => ⟨Nat.le_add_right .., Nat.add_lt_add_left i.2 a⟩,
    fun n => (bitsWord k).symm.injective <| funext fun i => by
      rw [Equiv.symm_apply_apply]; simp [bitsWord, Code.word, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]⟩
theorem picks_element (a : ℕ) : Picks (element · a) a (a + 128) :=
  (picks_word a 128).map (A' := Gf 128) ⟨Faest.GF.mk, Faest.GF.val, fun _ => rfl, fun _ => rfl⟩
theorem picks_fin (a k : ℕ) : Picks (fun n => (word n a k).toFin) a (a + k) := (picks_word a k).map BitVec.equivFin.toEquiv
theorem picks_block : Picks (block · 0) 0 320 :=
  (picks_bits (p := fun p : Fin 5 × ZMod 64 => 0 + 64 * p.1.val + p.2.val) (by simpa using block_inj)
    fun p => ⟨Nat.zero_le _, by simpa using block_lt p⟩).map (Equiv.curry ..)
theorem picks_node : Picks (fun n => (word n 0 128, word n 128 128)) 0 256 :=
  (picks_word 0 128).prod (picks_word 128 128) (by decide) (by decide)
theorem picks_leaf : Picks (fun n => (word n 0 256, fun w => bit n (256 + wire w),
    fun m (t : Fin 11) => bit n (256 + (1195 + 11 * Code.mask m + t)))) 0 1664 := by
  let q : W.S.Mask × Fin 11 → ℕ := fun y => 256 + (1195 + 11 * Code.mask y.1 + y.2)
  have hq : Function.Injective q := fun x y e => by
    have := radix (a := Code.mask x.1) (a' := Code.mask y.1) x.2.2 y.2.2 (by simp only [q] at e; omega)
    exact Prod.ext (mask_inj this.1) (Fin.ext this.2)
  refine (picks_word 0 256).prod ((picks_bits (a := 256) (b := 1451) (fun _ _ e => wire_inj (Nat.add_left_cancel e))
    fun w => ⟨Nat.le_add_right .., Nat.add_lt_add_left (wire_lt w) _⟩).prod
    ((picks_bits (b := 1664) hq fun y => ?_).map (Equiv.curry ..)) (by decide) (by decide)) (by decide) (by decide)
  have := mask_lt y.1; have := y.2.2
  simp only [q]; omega
theorem picks_label : Picks (fun n m => bit n (Code.mask m)) 0 12 := picks_bits mask_inj fun m => ⟨Nat.zero_le _, mask_lt m⟩
theorem picks_matrix : Picks (fun n => (fun (r : Fin 4) k => element n (128 * (1203 * r + column k)), ())) 0 (128 * 4812) :=
  (Picks.rows (q := fun x : Fin 4 × _ => 1203 * x.1.val + column x.2)
    (fun a b e => have := radix (column_lt _) (column_lt _) e; Prod.ext (Fin.ext this.1) (column_inj this.2))
    (fun x => by have := column_lt x.2; have := x.1.2; omega) fun x => picks_element _).map
    ((Equiv.curry ..).trans (Equiv.prodPUnit _).symm)
theorem picks_weights : Picks (fun n k => element n (128 * check k)) 0 (128 * 2544) :=
  Picks.rows check_inj check_lt fun _ => picks_element _
theorem picks_chal : Picks (chal · 0) 0 121 := by
  refine picks_bits (p := fun p : {p : G.Pos // G.lead p.1} => 0 + 11 * p.1.1.val + p.1.2.val) ?_ fun p => ⟨Nat.zero_le _, ?_⟩
  · rintro ⟨⟨i, t⟩, _⟩ ⟨⟨i', t'⟩, _⟩ e
    obtain ⟨a, b⟩ := radix (n := 11) (a := i.val) (a' := i'.val) t.2 t'.2 (by simpa using e)
    obtain rfl := Fin.ext a
    rw [Fin.ext b]
  · have : p.1.1.val < 11 := p.1.1.2; have : p.1.2.val < 11 := p.1.2.2; omega

theorem unmarked {z} (h : Called z) (τ) : δ.ι.e τ ≠ z := by rcases τ with ⟨_ | _, _⟩ <;> rintro rfl <;> exact h
noncomputable def rest (z) (h : Called z) : Call := .inr (.inr ⟨.rest ⟨z, unmarked h⟩, fun _ e => by cases e; exact h⟩)
noncomputable def leafCall (σ : Dig) (s : Seed) (x : Leaf) : Call := rest (.leaf σ x.1 x.2 s) trivial
/-- The call that a bit serves. -/
noncomputable def back : Use × ℕ → Call
  | (.statement _ d x m v r, _) => .inr (.inr ⟨.outer (.inl (x, m, v, r)) fun _ => d, nofun⟩)
  | (.first σ d c γ, _) => .inr (.inr ⟨.outer (.inr (σ, c, γ)) d, nofun⟩)
  | (.second h α β, _) => rest (.second h α β ()) trivial
  | (.third h a c, _) => rest (.third h a c) trivial
  | (.grind h c, t) => if t < 121 then rest (.delta h c) trivial else rest (.grind h c) trivial
  | (.point x, _) => .inl x
  | (.output x v, _) => .inr (.inl (x, v))
  | (.ring R, _) => .inr (.inr ⟨.inner (.inl R), nofun⟩)
  | (.seed σ p s, _) => if h : p.val < 22528 then rest (.node σ p s) h else leafCall σ s (leafAt p)
  | (.lane j σ l, _) => .inr (.inr ⟨.inner (.inr (j, σ, l)), nofun⟩)
  | (.label σ e l, _) => rest (.label σ none e l) rfl
  | (.challenge false _ h, _) => rest (.one h) trivial
  | (.challenge true _ h, _) => rest (.chi h) trivial
def Good (c : Call) : Prop := ∃ (B : Type) (e : (B → Bool) ≃ c.Ans) (p : B → Use × ℕ), Function.Injective p ∧ (∀ i, back (p i) = c) ∧
  ∀ F fill, c.answer F fill = e fun i => sb (F (p i).1.string) (p i).2
theorem good_one {c : Call} (x : Use) {r : ℕ → c.Ans} {k} (h : Picks r a b) (hk : b ≤ 8 * k) (hb : ∀ t, a ≤ t → t < b → back (x, t) = c)
    (e : ∀ F fill, c.answer F fill = r (lead (F x.string) k)) : Good c :=
  let ⟨B, p, e', hp, hr, h⟩ := h
  ⟨B, e', fun i => (x, p i), fun _ _ h => hp (congrArg Prod.snd h), fun i => hb _ (hr i).1 (hr i).2,
    fun F fill => by rw [e, h]; exact congrArg e' (funext fun i => lead_bit _ ((hr i).2.trans_le hk))⟩
theorem good_eight {c : Call} (χ d) {r : ℕ → c.Ans} {k} (h : Picks r a b) (hk : b ≤ 8 * k) (hb : ∀ j t, back (.challenge χ j d, t) = c)
    (e : ∀ F fill, c.answer F fill = r (lead (spread F .Shake χ d) k)) : Good c := by
  obtain ⟨B, p, e', hp, hr, h⟩ := h
  refine ⟨B, e', fun i => (.challenge χ (.ofNat 8 (p i / 64)) d, 64 * (p i / 512) + p i % 64), fun i j h => hp ?_, fun i => hb .., fun F fill => ?_⟩
  · simp only [Prod.mk.injEq, Use.challenge.injEq, Fin.ext_iff, Fin.val_ofNat] at h; omega
  · rw [e, h]
    exact congrArg e' (funext fun i => (lead_bit _ ((hr i).2.trans_le hk)).trans (sb_dealt (fun j => F (Use.challenge χ j d).string) _))
theorem good (c : Call) : Good c := by
  have dig := picks_word 0 256
  rcases c with x | ⟨x, v⟩ | ⟨(R | ⟨j, σ, l⟩) | ⟨⟨x, m, v, r⟩ | ⟨σ, c, γ⟩, d⟩ | ⟨z, hz⟩, h⟩
  · exact good_one (k := 40) (.point x) picks_block le_rfl (fun _ _ _ => rfl) fun _ _ => rfl
  · refine good_one (k := 32) (.output x v) (Picks.rows (k := 32) Fin.val_injective Fin.isLt fun i : Fin 32 => picks_fin (8 * i.val) 8)
      le_rfl (fun _ _ _ => rfl) fun F _ => funext fun i => Fin.ext (Nat.eq_of_testBit_eq fun t => ?_)
    refine .trans ?_ (BitVec.getLsbD_ofNat ..).symm
    by_cases c : t < 8
    · have := i.2
      rw [Nat.testBit_shiftRight, lead_bit _ (by omega), sb, show (8 * i.val + t) / 8 = i by omega, show (8 * i.val + t) % 8 = t by omega,
        decide_eq_true c]; rfl
    · rw [high_bit (k := 8) (Fin.isLt _) (by omega), decide_eq_false c]; rfl
  · exact good_one (k := 32) (.ring R) dig le_rfl (fun _ _ _ => rfl) fun _ _ => rfl
  · exact good_one (k := 32) (.lane j σ l) dig le_rfl (fun _ _ _ => rfl) fun _ _ => rfl
  · obtain ⟨d, rfl⟩ : ∃ d', d = fun _ => d' := ⟨d (0 : Fin 1), funext fun i : Fin 1 => congrArg d (Subsingleton.elim (α := Fin 1) _ _)⟩
    exact good_one (k := 32) (.statement .Shake d x m v r) dig le_rfl (fun _ _ _ => rfl) fun _ _ => rfl
  · exact good_one (k := 32) (.first σ d c γ) dig le_rfl (fun _ _ _ => rfl) fun _ _ => rfl
  have h' : Called z := h _ rfl
  rcases z with _ | _ | _ | ⟨σ, p, s⟩ | ⟨σ, i, j, s⟩ | ⟨σ, t, e, l⟩ | _ | ⟨d, α, β, _⟩ | _ | ⟨d, a, c⟩ | d | _ | d | ⟨d, c⟩ | ⟨d, c⟩
  case salt | coins | keyed | first | next | ask => exact False.elim h'
  · exact good_one (k := 32) (.seed σ ⟨p, lt_trans h' (by decide)⟩ s) picks_node le_rfl (fun _ _ _ => dif_pos h') fun _ _ => dif_pos h'
  · exact good_one (k := 208) (.seed σ ⟨spotOf ⟨i, j⟩, (spotOf_bounds _).2⟩ s) picks_leaf le_rfl
      (fun _ _ _ => (dif_neg (spotOf_bounds _).1.not_gt).trans (congrArg (leafCall σ s) (leafAt_spotOf ⟨i, j⟩))) fun _ _ => rfl
  · obtain rfl : t = none := h'
    exact good_one (k := 8) (.label σ e l) picks_label (by decide) (fun _ _ _ => rfl) fun _ _ => rfl
  · exact good_one (k := 32) (.second d α β) dig le_rfl (fun _ _ _ => rfl) fun _ _ => rfl
  · exact good_one (k := 32) (.third d a c) dig le_rfl (fun _ _ _ => rfl) fun _ _ => rfl
  · exact good_eight (k := 16 * 4812) false d picks_matrix (by decide) (fun _ _ => rfl) fun _ _ => rfl
  · exact good_eight (k := 16 * 2544) true d picks_weights (by decide) (fun _ _ => rfl) fun _ _ => rfl
  · exact good_one (k := 24) (.grind d c) (picks_fin 121 16) (by decide) (fun _ h _ => if_neg h.not_gt) fun _ _ => rfl
  · exact good_one (k := 24) (.grind d c) picks_chal (by decide) (fun _ _ h => if_pos h) fun _ _ => rfl
theorem separates : Separates := by
  choose B e p hp hb h using good
  refine ⟨string_inj, ⟨B, e, fun x => p x.1 x.2, ?_, fun F fill c => h c F fill⟩, fun F u fill z hz => ?_⟩
  · rintro ⟨c, x⟩ ⟨c', y⟩ (e : p c x = p c' y)
    obtain rfl : c = c' := by rw [← hb c x, e, hb]
    rw [hp c e]
  · rcases z with _ | _ | _ | _ | _ | ⟨_, _ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
    case node => exact dif_neg hz
    case label.none => exact absurd rfl hz
    case salt | coins | keyed | first | next | ask | label.some => rfl
    all_goals exact absurd trivial hz
end VrfRefine.AsconRingHash
