import Validator.ValidatorProofs.GlueIface
import Validator.ValidatorProofs.CoinLengths
import Validator.ValidatorProofs.Gen
/-! The laws of a group's coins. -/
open Finset LoggedLedger.ApprovalProof
open scoped Classical
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator
open _root_.ByteValidator.Core
section
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
/-- On ok, k is no likelier than uniform. -/
def Lk (ok : α → Prop) (k : α → β) : Prop := ∀ E, PolyMultLevels.Pr (fun a => ok a ∧ E (k a)) ≤ PolyMultLevels.Pr E
theorem Lk.of {k : α → β} (h : ∀ E : β → Prop, PolyMultLevels.Pr (fun a => E (k a)) ≤ PolyMultLevels.Pr E) : Lk (fun _ => True) k := fun E => (PolyMultLevels.Pr_mono fun _ x => x.2).trans (h E)
theorem Lk.equiv (e : α ≃ β) : Lk (fun _ => True) e := .of fun E => (PolyMultLevels.Pr_equiv e E).le
theorem Lk.left {ok} {k : α → β} (h : Lk ok k) : Lk (fun z : α × γ => ok z.1) fun z => (k z.1, z.2) := fun E => by
  rw [PolyMultLevels.Pr_swap, PolyMultLevels.Pr_swap E]; exact PolyMultLevels.Pr_prod_mono fun c => h fun b => E (b, c)
theorem Core.Draws.then {α β : Type} {i i' : Fintype α} {j j' : Fintype β} {b ok ok' ok''} {k : Ans → α} {k' : α → β} {k'' : Ans → β}
    (h : @Draws _ _ _ _ i b ok k) (t : @Lk _ _ i' j' ok' k') (e : ∀ a, ok'' a → ok a ∧ ok' (k a) ∧ k'' a = k' (k a)) : @Draws _ _ _ _ j b ok'' k'' := fun E => by
  cases Subsingleton.elim i i'; cases Subsingleton.elim j j'
  exact (TapeTheorems.Law.P_mono _ fun a x => ⟨(e a x.1).1, (e a x.1).2.1, (e a x.1).2.2 ▸ x.2⟩).trans
    ((h fun c => ok' c ∧ E (k' c)).trans (mul_le_mul_of_nonneg_left (t E) (by positivity)))
theorem pr_find [Nonempty α] (p : α → Bool) (E : α → Prop) {e : ℝ} (e0 : 0 ≤ e) (h : PolyMultLevels.Pr (fun x => p x ∧ E x) + PolyMultLevels.Pr (¬ p ·) * e ≤ e) :
    ∀ n, PolyMultLevels.Pr (fun w : Fin n → α => ∃ x ∈ (List.ofFn w).find? p, E x) ≤ e
  | 0 => (PolyMultLevels.Pr_false nofun).trans_le e0
  | n + 1 => by
    rw [Pr_inst _ inferInstance, ← PolyMultLevels.Pr_equiv (Fin.consEquiv fun _ => α)]
    refine le_trans (PolyMultLevels.Pr_mono (F := fun z : α × (Fin n → α) => (p z.1 ∧ E z.1) ∨ (¬ p z.1 ∧ ∃ x ∈ (List.ofFn z.2).find? p, E x)) ?_) ((PolyMultLevels.Pr_or_le _ _).trans
      ((add_le_add (Pr_fst fun x => p x ∧ E x).le ((PolyMultLevels.Pr_both (E := (¬ p ·)) (E' := fun w : Fin n → α => ∃ x ∈ (List.ofFn w).find? p, E x)).trans (mul_le_mul_of_nonneg_left (pr_find p E e0 h n) (PolyMultLevels.Pr_nonneg _)))).trans h))
    rintro ⟨a, w⟩ ⟨x, m, y⟩
    rw [List.ofFn_succ, List.find?_cons] at m
    split at m
    · cases m; exact .inl ⟨‹_›, y⟩
    · exact .inr ⟨Bool.eq_false_iff.1 ‹_›, x, m, y⟩
/-- The first of n draws that meets p, read through e. -/
theorem Lk.first (p : α → Bool) (e : {x // p x} ≃ β) (b : β) (n) : ∃ k : (Fin n → α) → β, Lk (fun w => ((List.ofFn w).find? p).isSome) k ∧
    ∀ w x, (List.ofFn w).find? p = some x → (e.symm (k w)).1 = x := by
  have : Nonempty α := ⟨e.symm b⟩
  let f := fun x => if h : p x then e ⟨x, h⟩ else b
  refine ⟨fun w => ((List.ofFn w).find? p).elim b f, fun E => le_trans (PolyMultLevels.Pr_mono fun w y => ?_) (pr_find p (E ∘ f) (PolyMultLevels.Pr_nonneg _) (le_of_eq ?_) n),
    fun w x h => by simp only [h, Option.elim, f, dif_pos (List.find?_some h), e.symm_apply_apply]⟩
  · obtain ⟨x, h⟩ := Option.isSome_iff_exists.1 y.1
    exact ⟨x, h, (by simpa only [h] using y.2 : E ((some x).elim b f))⟩
  · have c1 : #{x | p x ∧ (E ∘ f) x} = #{y | E y} := card_nbij' f (fun y => e.symm y) (fun x h => by simpa using (by simpa using h : _ ∧ _).2)
      (fun y h => by simpa [f, (e.symm y).2] using h) (fun x h => by simp [f, (by simpa using h : _ ∧ _).1]) fun y _ => by simp [f, (e.symm y).2]
    have c2 : (#{x | ¬ p x} + Fintype.card β : ℝ) = Fintype.card α := by
      rw [← Fintype.card_congr e, Fintype.card_subtype, add_comm]; exact_mod_cast card_filter_add_card_filter_not _
    have : Nonempty β := ⟨b⟩
    have : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    have k : ∀ (Q : α → Prop) [DecidablePred Q], PolyMultLevels.Pr Q = #{x | Q x} / Fintype.card α := fun Q _ => by unfold PolyMultLevels.Pr; congr
    rw [k, k, c1, eq_sub_of_add_eq c2, PolyMultLevels.Pr]; field_simp; ring
end
/-- Byte n of an answer. -/
def byN (a : Ans) (n : ℕ) : Byte := (a (Fin.ofNat 512 (n / 64))).1[n % 64]!
theorem flat_get (a : ℕ → Wd 64) : ∀ m i, i < 64 * m → ((List.range m).map fun i => (a i).1).flatten[i]? = (a (i / 64)).1[i % 64]?
  | m + 1, i, h => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.getElem?_append, flat_len]
    split
    · exact flat_get a m i ‹_›
    · rw [show i / 64 = m by omega, show i % 64 = i - 64 * m by omega]; simp
theorem sl_out (a : Ans) {n o w} (j) (h : o + w ≤ n) : sl (a.out n j) o w = List.ofFn fun t : Fin w => byN a (64 * j + o + t) := by
  rw [sl, slice_eq _ (by rwa [out_len])]
  refine congrArg _ (funext fun t => ?_)
  rw [byN, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, Ans.out, List.getElem?_take_of_lt (by omega),
    flat_get (fun i => a (Fin.ofNat 512 (j + i))) _ _ (by omega), show (64 * j + o + t) / 64 = j + (o + t) / 64 by omega,
    show (64 * j + o + t) % 64 = (o + t) % 64 by omega]
theorem zb_val {i a} (h : zbits i a) : val [(a 0).1[0]!, (a 0).1[1]!, (a 0).1[2]!] % 2 ^ (if i = 6 then 20 else 18) = 0 := by
  simp only [zbits, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨x, y⟩, h⟩ := h
  rw [x, y]
  generalize (a 0).1[2]! = z at h
  revert z
  split <;> decide +kernel
/-- Ground bits, and strings of v and w bytes at places apart, after block 0. -/
theorem draws {ι κ : Type} [Fintype ι] [Fintype κ] (v w : ℕ) (σ : ι → ℕ) (τ : κ → ℕ) (i)
    (h : Function.Injective (Sum.elim (fun z : ι × Fin v => σ z.1 + z.2) fun z : κ × Fin w => τ z.1 + z.2))
    (l : (∀ x, 64 ≤ σ x ∧ σ x + v ≤ 32768) ∧ ∀ x, 64 ≤ τ x ∧ τ x + w ≤ 32768) : Draws (if i = 6 then 20 else 18) (zbits i ·)
      fun a => (fun x (t : Fin v) => byN a (σ x + t), fun x (t : Fin w) => byN a (τ x + t)) := fun E => by
  let s : ι × Fin v ⊕ κ × Fin w → ℕ := Sum.elim (fun z => σ z.1 + z.2) fun z => τ z.1 + z.2
  have b : ∀ x, 64 ≤ s x ∧ s x < 32768 := by
    rintro (⟨x, t⟩ | ⟨x, t⟩) <;> simp only [s, Sum.elim_inl, Sum.elim_inr]
    exacts [by have := l.1 x; omega, by have := l.2 x; omega]
  let n : Fin 3 ⊕ ι × Fin v ⊕ κ × Fin w → ℕ := Sum.elim (·.1) s
  have inj : Function.Injective fun x => ((Fin.ofNat 512 (n x / 64), Fin.ofNat 64 (n x)) : Fin 512 × Fin 64) := by
    rintro (x | x) (y | y) e <;> simp only [n, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e
    exacts [congrArg _ (Fin.ext (by omega)), by have := b y; omega, by have := b x; omega, congrArg _ (h (by have := b x; have := b y; show s x = s y; omega))]
  let e : (Fin 3 ⊕ ι × Fin v ⊕ κ × Fin w → Byte) ≃ (Fin 3 → Byte) × (ι → Fin v → Byte) × (κ → Fin w → Byte) := (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (.prodCongr (.refl _) ((Equiv.sumArrowEquivProdArrow _ _ _).trans (.prodCongr (.curry _ _ _) (.curry _ _ _))))
  let Z := fun x : Fin 3 → Byte => val (List.ofFn x) % 2 ^ (if i = 6 then 20 else 18) = 0
  have := (Pr_slice inj fun x => Z (e x).1 ∧ E (e x).2).trans (PolyMultLevels.Pr_equiv e fun c => Z c.1 ∧ E c.2)
  rw [P_unif]
  refine ((PolyMultLevels.Pr_mono fun a x => ⟨(congrArg (val · % _ = 0) (by simp [List.ofFn_succ, e, n, byt])).mp (zb_val x.1), x.2⟩).trans_eq ((Pr_inst _ _ _).trans this)).trans ((PolyMultLevels.Pr_both (E := Z)).trans
    (mul_le_mul_of_nonneg_right ((Pr_low (by split <;> decide)).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])) (PolyMultLevels.Pr_nonneg _)))
/-- Word i of a string, in the leaf's field map. -/
def ckw (s : Str) (i : ℕ) : F := phi (F.word s i)
noncomputable def kwE : (Fin 16 → Byte) ≃ F := wordE.trans (.ofBijective _ phi_bij)
theorem word_out (a : Ans) {n i} (j) (h : 16 * i + 16 ≤ n) : F.word (a.out n j) i = wordE fun t => byN a (64 * j + 16 * i + t) :=
  (word_take _ _).trans (congrArg (F.word · 0) (sl_out a j h))
theorem wlaw {ι : Type} [Fintype ι] {σ : ι → ℕ} (h : Function.Injective σ) (l : ∀ x, σ x < 2044) {i} (n : i ≠ 6) :
    Draws 18 (zbits i ·) fun a x (t : Fin 16) => byN a (64 * 1 + 16 * σ x + t) := by
  have := draws 16 0 (64 * 1 + 16 * σ ·) Empty.elim i (by
    rintro (⟨x, t⟩ | ⟨⟨⟩, _⟩) (⟨y, u⟩ | ⟨⟨⟩, _⟩) e
    simp only [Sum.elim_inl] at e
    rw [h (by omega : σ x = σ y), Fin.ext (by omega : t.1 = u.1)]) ⟨fun x => by have := l x; omega, nofun⟩
  rw [if_neg n] at this
  exact this.then (.of fun E => (Pr_fst E).le) fun a x => ⟨x, trivial, rfl⟩
theorem first4_eq {a : Ans} {n k p} (h : 16 * (k + 4) ≤ n) : (first4 (a.out n 1) k p).map (F.word · 0) =
    (List.ofFn fun i : Fin 4 => wordE fun t => byN a (64 * 1 + 16 * (k + i) + t)).find? p := by
  refine (List.find?_map (f := (F.word · 0))).symm.trans (congrArg _ (List.ext_getElem (by simp) fun i l _ => ?_))
  have : i < 4 := by simpa using l
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_ofFn, sl_out a 1 (by omega)]; rfl
namespace Tables
variable (T : Tables)
theorem law1 : Draws 18 (T.okA 0) fun a => ((fun j => ckw (a.out 20480 1) j, fun j _ => ckw (a.out 20480 1) (640 + j)) : ClaimLayer.Coin1 F Unit 640) :=
  (wlaw (σ := Sum.elim (fun j : Fin 640 => j.1) fun j : Fin 640 × Unit => 640 + j.1) (by
    rintro (x | ⟨x, ⟨⟩⟩) (y | ⟨y, ⟨⟩⟩) e <;> simp [Fin.ext_iff] at e ⊢ <;> omega) (by rintro (x | x) <;> simp <;> omega) (by decide)).then
    (.equiv ((Equiv.piCongrRight fun _ => kwE).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans (.prodCongr (.refl _) (.curry _ _ _))))) fun a x =>
    ⟨x.1, trivial, Prod.ext (funext fun j => congrArg phi (word_out a 1 (by omega))) (funext₂ fun j _ => congrArg phi (word_out a 1 (by omega)))⟩
theorem law2 (h : T.nv ≤ 2044) : Draws 18 (T.okA 1) fun a (j : Fin T.nv) => ckw (a.out (16 * T.nv) 1) j :=
  (wlaw Fin.val_injective (fun x => x.2.trans_le h) (by decide)).then (.equiv (.piCongrRight fun _ => kwE)) fun a x =>
    ⟨x.1, trivial, funext fun j => congrArg phi (word_out a 1 (by omega))⟩
/-- The coins off the axes D_i = the first 64, 32, m3 points. -/
theorem lawr (i : Fin 3) {D : Finset F} (h : ∀ x, x ∈ D ↔ ∃ j < ![64, 32, T.m3] i, wt j = x) (r : {r // r ∉ D}) :
    ∃ k : Ans → {r // r ∉ D}, Draws 18 (T.okA (i + 2)) k ∧ ∀ a w, T.coin (i + 2) a = some w → (k a).1 = ckw w 0 := by
  have c : ∀ a, T.coin (i + 2) a = first4 (a.out 64 1) 0 (offAxis (![64, 32, T.m3] i)) := fun a => by fin_cases i <;> rfl
  let e : {x // offAxis (![64, 32, T.m3] i) x} ≃ {r // r ∉ D} := (Equiv.ofBijective _ phi_bij).subtypeEquiv fun x => by simp [h, offAxis]
  obtain ⟨k, a, b⟩ := Lk.first _ e r 4
  refine ⟨fun a => k fun j => wordE fun t => byN a (64 * 1 + 16 * (0 + j) + t), ((wlaw (σ := fun j : Fin 4 => 0 + j) (fun _ _ e => Fin.ext (by simpa using e))
    (fun x => by omega) (by omega)).then (j := inferInstance) (.equiv (.piCongrRight fun _ => wordE)) fun _ x => ⟨x, trivial, rfl⟩).then a fun a x => ⟨x.1, ?_, rfl⟩, fun a w x => ?_⟩
  · exact (congrArg _ (first4_eq le_rfl)).symm.trans (Option.isSome_map.trans (c a ▸ x.2))
  · rw [ckw, ← b _ (F.word w 0) ((first4_eq le_rfl).symm.trans (congrArg _ ((c a).symm.trans x)))]
    exact congrArg Subtype.val (e.apply_symm_apply _).symm
noncomputable def syE : (Fin 2 → Byte) ≃ B16 := (valE 2).trans (.ofBijective (fun x => syB x) ((Fintype.bijective_iff_injective_and_card _).2
  ⟨fun x y e => Fin.ext (sy_inj x.2 y.2 (congrArg Subtype.val e)), by simp [card16]⟩))
/-- The sixth coin: xi, theta, nO symbols, 640 words. -/
theorem law6 (h : T.nO ≤ 160) {W : Type} {I : Finset W} (u : I ↪ Fin T.nO) : ∃ k : Ans → ClaimLayer.Coin6 F2 B16 F I 640, Draws 18 (T.okA 5) k ∧
    ∀ a w, T.coin 5 a = some w → (k a).1.1.1 = ckw w 1 ∧ (k a).1.2.1 = ckw w 0 ∧ (∀ j, (k a).1.2.2 j = ckw (w.drop (32 + 2 * T.nO)) j) ∧
      ∀ x, (k a).2 x = syB (val (sl w (32 + 2 * u x) 2)) := by
  let e : {x : F // x.hi != 0} ≃ ClaimLayer.Theta F2 F := (Equiv.ofBijective _ phi_bij).subtypeEquiv fun x => by simp [deg_iff, phi_mem64]
  obtain ⟨k, a, b⟩ := Lk.first _ e (e ⟨⟨0, 1⟩, rfl⟩) 4
  have d := draws 16 2 (Sum.elim (fun j : Fin 4 => 64 * 1 + 16 * (1 + j)) (Option.elim · (64 * 1 + 16 * 0) fun j : Fin 640 => 64 * 8 + 16 * j))
    (fun x : I => 64 * 1 + (128 + 2 * u x)) 5 (by
      rintro (⟨x | _ | x, t⟩ | ⟨x, t⟩) (⟨y | _ | y, s⟩ | ⟨y, s⟩) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Option.elim] at e <;>
        first | omega | (rw [u.injective (Fin.ext (by omega : (u x).1 = u y)), Fin.ext (by omega : t.1 = s.1)]) | (simp [Fin.ext_iff]; omega))
    ⟨by rintro (x | _ | x) <;> simp <;> omega, fun x => by omega⟩
  let q : (Fin 4 ⊕ Option (Fin 640) → Fin 16 → Byte) × (I → Fin 2 → Byte) ≃ ((Fin 4 → F) × F × (Fin 640 → F)) × (I → B16) :=
    .prodCongr ((Equiv.sumArrowEquivProdArrow _ _ _).trans (.prodCongr (.piCongrRight fun _ => wordE)
      ((Equiv.piCongrRight fun _ => kwE).trans .piOptionEquivProd))) (.piCongrRight fun _ => syE)
  have d2 := d.then (j := inferInstance) (.equiv q) fun _ x => ⟨x, trivial, rfl⟩
  refine ⟨_, d2.then (a.left (γ := F × (Fin 640 → F))).left fun a x => ⟨x.1, ?_, rfl⟩, fun a w x0 => ?_⟩
  · exact (congrArg _ (first4_eq (by omega))).symm.trans (Option.isSome_map.trans (Option.isSome_map.symm.trans x.2))
  obtain ⟨z, x, rfl⟩ := Option.map_eq_some_iff.1 x0
  have l := first4_len (by rw [out_len]; omega) x
  have l0 : ((a.out (128 + 2 * T.nO) 1).take 16).length = 16 := by simp [out_len]; omega
  have dr : ∀ (s : Str) n, ((a.out (128 + 2 * T.nO) 1).take 16 ++ (z ++ s)).drop (32 + n) = s.drop n := fun s n => by
    rw [← List.drop_drop, ← List.append_assoc, List.drop_left' (by rw [List.length_append, l, l0])]
  refine ⟨?_, ?_, fun j => ?_, fun y => ?_⟩
  · rw [ckw, word_take, List.drop_left' l0, List.take_left' l, ← b _ (F.word z 0) ((first4_eq (by omega)).symm.trans (congrArg _ x))]
    exact congrArg Subtype.val (e.apply_symm_apply _).symm
  · rw [ckw, word_take, List.drop_zero, List.take_left' l0]
    exact congrArg phi ((word_out a 1 (by omega)).symm.trans (word_take _ 0))
  · rw [dr, List.drop_left' (by simp [out_len])]
    exact congrArg phi (word_out a 8 (by omega)).symm
  · have := (u y).2
    rw [sl, dr, List.drop_append_of_le_length (by simp [out_len]), List.take_append_of_le_length (by simp [out_len]; omega), List.drop_drop]
    exact congrArg (fun s => syB (val s)) (sl_out a 1 (by omega)).symm
abbrev Om := (Fin 24 → Fin (2 ^ 32)) × (Fin 64 → Fin 1024)
omit T
noncomputable def v4 : (Fin 4 → Byte) ≃ Fin (2 ^ 32) := (valE 4).trans (finCongr (by norm_num))
def u4 : Fin (2 ^ 32) ≃ Fin 1024 × Fin (2 ^ 22) := (finCongr (by norm_num)).trans finProdFinEquiv.symm
theorem u4_val (x) : (u4 x).1.1 = x.1 / 2 ^ 22 := rfl
theorem v4_eq (a) {i} (l : i < 64) : v4 (fun t => byN a (64 * 1 + 4 * i + t)) = w32n a i := Fin.ext (congrArg val (sl_out a 1 (by omega)).symm)
def Lo (ω : Fin 24 → Fin (2 ^ 32)) : List ℕ := opnL fun i => ω ⟨23 - i, by omega⟩
def sel (ω : Fin 24 → Fin (2 ^ 32)) (s : Fin 64) : Fin 40 ⊕ Fin 64 := if h : s.1 ∈ Lo ω then
  .inl ⟨(Lo ω).idxOf s.1, (List.idxOf_lt_length_of_mem h).trans_eq (opnL_len _)⟩ else .inr s
theorem sel_inj (ω) : Function.Injective (sel ω) := fun s t e => by
  simp only [sel] at e
  split_ifs at e with a b
  exacts [Fin.ext ((List.idxOf_inj a).1 (congrArg Fin.val (Sum.inl.inj e))), Sum.inr.inj e]
theorem Lo_eq (X : ℕ → Fin (2 ^ 32)) : Lo (fun k => X (24 - 1 - k)) = opnL (X ·) := by
  have : shutOf (fun i => X (24 - 1 - (23 - i))) = shutOf (X ·) := List.map_congr_left fun k l =>
    arrN_congr _ (fun i x => by have := List.mem_range.1 l; rw [show 24 - 1 - (23 - i) = i by omega]) _
  rw [Lo, opnL, this, opnL]
def off : Fin 40 ⊕ Fin 64 → ℕ := Sum.elim (64 * 1 + 4 * ·) (320 + 4 * ·)
noncomputable def k7 (a : Ans) : Om := let ω := fun k : Fin 24 => w32n a (40 + (24 - 1 - k)); (ω, fun s => (u4 (v4 fun t => byN a (off (sel ω s) + t))).1)
theorem k7_law (T : Tables) : Draws 20 (T.okA 6) k7 := by
  have d := draws 4 4 (fun k : Fin 24 => 64 * 1 + 4 * (40 + (24 - 1 - k))) off 6 (by
      rintro (⟨x, t⟩ | ⟨x | x, t⟩) (⟨y, s⟩ | ⟨y | y, s⟩) e <;> simp only [off, Sum.elim_inl, Sum.elim_inr] at e <;> first | omega | (simp [Fin.ext_iff]; omega))
    ⟨fun x => by omega, by rintro (x | x) <;> simp [off] <;> omega⟩
  have t : Lk (fun _ => True) fun z : (Fin 24 → Fin (2 ^ 32)) × (Fin 40 ⊕ Fin 64 → Fin (2 ^ 32)) => ((z.1, fun s => (u4 (z.2 (sel z.1 s))).1) : Om) :=
    .of fun E => PolyMultLevels.Pr_prod_mono fun ω => ((Pr_inst _ _ _).trans ((Pr_inj (sel_inj ω) fun y => E (ω, fun s => (u4 (y s)).1)).trans ((Pr_inst _ _ _).trans
      ((PolyMultLevels.Pr_equiv ((Equiv.piCongrRight fun _ => u4).trans (.arrowProdEquivProdArrow _ _ _)) fun y => E (ω, y.1)).trans (Pr_fst fun y => E (ω, y)))))).le
  exact (d.then (j := inferInstance) (k'' := fun a => ((k7 a).1, fun y => v4 fun t => byN a (off y + t)))
    (.equiv (.prodCongr (.piCongrRight fun _ => v4) (.piCongrRight fun _ => v4))) fun a x =>
    ⟨x, trivial, Prod.ext (funext fun k => (v4_eq a (by omega)).symm) rfl⟩).then t fun a x => ⟨x.1, trivial, rfl⟩
theorem k7_mem (a) {s} (m : s ∈ opn fun k => w32n a (40 + k)) : 1024 * s.1 + ((k7 a).2 s).1 ∈ places a := by
  have h2 : Lo (k7 a).1 = _ := Lo_eq fun k => w32n a (40 + k)
  have h3 : s.1 ∈ Lo (k7 a).1 := h2 ▸ mem_opnL.2 ⟨s, m, rfl⟩
  have h4 := (List.idxOf_lt_length_of_mem h3).trans_eq (opnL_len _)
  rw [places_eq, ← h2]
  refine List.mem_map.2 ⟨(s.1, (Lo (k7 a).1).idxOf s.1), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_idxOf h3), congrArg _ ?_⟩
  show _ = (u4 (v4 fun t => byN a (off (sel (k7 a).1 s) + t))).1.1
  rw [sel, dif_pos h3, u4_val, ← v4_eq a (by omega)]; rfl
/-- The last coin: its open strata and points are the places. -/
theorem law7 (T : Tables) : ∃ (draw : Om → ClaimLayer.Coin7 (Fin 64) (Fin 1024) 40) (k : Ans → Om), ClaimLayer.Near draw (1 + 1 / 2 ^ 19) ∧ Draws 20 (T.okA 6) k ∧
    ∀ a, ∀ s ∈ (draw (k a)).1.1, 1024 * s.1 + ((draw (k a)).2 s).1 ∈ places a := by
  obtain ⟨draw, e, nr⟩ := ClaimLayer.LayerProofs.draw_words_shift (Pt := Fin 1024) (Draw.lists (S := 64)) (by simp) (by decide : 24 ≤ 63) (t := 40) (by simp)
  refine ⟨draw, k7, by convert nr, k7_law T, fun a s m => (e _).2 ▸ k7_mem a ?_⟩
  rw [(e _).1, @mem_compl _ _ _ (_), @List.mem_toFinset _ (_)] at m
  rw [opn, mem_compl, List.mem_toFinset]
  exact m
end Tables
end ByteValidator
#print axioms ByteValidator.Tables.law6
#print axioms ByteValidator.Tables.law7
