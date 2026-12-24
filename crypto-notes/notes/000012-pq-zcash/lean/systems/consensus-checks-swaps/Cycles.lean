import Polarity
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.TFAE
/-! Theorem 1 with its four conditions, and Corollary 2 along one chain. -/
set_option linter.unusedSectionVars false
namespace WriteSolvency
open Finset
variable {W C : Type} [DecidableEq W] [DecidableEq C]
/-- distinct claimants f 0, ..., f (g-1) of one credit, each blind to the next and the last blind to the first -/
def BlindCycle (S : Finset W) (V : W → Finset W) (K : W → Finset C) : Prop :=
  ∃ (c : C) (g : ℕ) (f : ℕ → W), 0 < g ∧ Set.InjOn f (Set.Iio g) ∧ ∀ i < g, f i ∈ S ∧ c ∈ K (f i) ∧ f ((i + 1) % g) ∉ V (f i)
/-- the claimants of each credit have a linear order in which each sees all earlier ones -/
def Ordered (S : Finset W) (V : W → Finset W) (K : W → Finset C) : Prop :=
  ∀ c, ∃ rk : W → ℕ, Set.InjOn rk {w | w ∈ S ∧ c ∈ K w} ∧ ∀ w ∈ S, ∀ x ∈ S, c ∈ K w → c ∈ K x → rk x < rk w → x ∈ V w
theorem top_ordered {S : Finset W} {V : W → Finset W} {K : W → Finset C} (h : Top S V K) : Ordered S V K := by
  intro c
  have key : ∀ n, ∀ A ⊆ S, A.card = n → (∀ w ∈ A, c ∈ K w) → ∃ rk : W → ℕ, (∀ w ∈ A, rk w < n) ∧ Set.InjOn rk A ∧
      ∀ w ∈ A, ∀ x ∈ A, rk x < rk w → x ∈ V w := by
    intro n
    induction n with
    | zero => intro A _ e _; rw [card_eq_zero.1 e]; exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    | succ n ih =>
      intro A hA e hc
      obtain ⟨t, ht, top⟩ := h c A hA (card_pos.1 (by omega)) hc
      obtain ⟨rk, b, inj, ord⟩ := ih (A.erase t) ((erase_subset _ _).trans hA) (by rw [card_erase_of_mem ht]; omega)
        fun w hw => hc w (mem_of_mem_erase hw)
      have lt : ∀ w ∈ A, w ≠ t → rk w < n := fun w hw ne => b w (mem_erase.2 ⟨ne, hw⟩)
      refine ⟨fun w => if w = t then n else rk w, fun w hw => ?_, fun w hw x hx q => ?_, fun w hw x hx q => ?_⟩
      · by_cases p : w = t
        · simp [p]
        · have := lt w hw p; simp [p]; omega
      · by_cases p : w = t <;> by_cases r : x = t <;> simp only [p, r, if_true, if_false] at q
        · rw [p, r]
        · have := lt x hx r; omega
        · have := lt w hw p; omega
        · exact inj (mem_coe.2 (mem_erase.2 ⟨p, hw⟩)) (mem_coe.2 (mem_erase.2 ⟨r, hx⟩)) q
      · by_cases p : w = t
        · exact p ▸ top x hx
        · by_cases r : x = t <;> simp only [p, r, if_true, if_false] at q
          · have := lt w hw p; omega
          · exact ord w (mem_erase.2 ⟨p, hw⟩) x (mem_erase.2 ⟨r, hx⟩) q
  obtain ⟨rk, -, inj, ord⟩ := key _ (S.filter fun w => c ∈ K w) (filter_subset _ _) rfl fun w hw => (mem_filter.1 hw).2
  exact ⟨rk, fun w hw x hx => inj (mem_coe.2 (mem_filter.2 hw)) (mem_coe.2 (mem_filter.2 hx)),
    fun w hw x hx a b => ord w (mem_filter.2 ⟨hw, a⟩) x (mem_filter.2 ⟨hx, b⟩)⟩
theorem cycle_of_not_top {S : Finset W} {V : W → Finset W} {K : W → Finset C} (h : ¬ Top S V K) : BlindCycle S V K := by
  simp only [Top, not_forall, not_exists, not_and] at h
  obtain ⟨c, A, hA, ⟨a, ha⟩, hc, no⟩ := h
  have : ∀ w : A, ∃ x : A, x.1 ∉ V w := fun w => by
    obtain ⟨x, hx, b⟩ := no w w.2; exact ⟨⟨x, hx⟩, b⟩
  choose nx hnx using this
  obtain ⟨p, hp⟩ : ∃ p, p ∈ Function.periodicPts nx := by
    obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => nx^[n] ⟨a, ha⟩
    wlog lt : i < j generalizing i j
    · exact this j i ne.symm e.symm (by omega)
    exact ⟨nx^[i] ⟨a, ha⟩, j - i, by omega, by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]; exact e.symm⟩
  refine ⟨c, Function.minimalPeriod nx p, fun i => nx^[i] p, Function.minimalPeriod_pos_of_mem_periodicPts hp,
    fun i hi j hj e => Function.iterate_injOn_Iio_minimalPeriod hi hj (Subtype.ext e), fun i _ => ⟨hA (nx^[i] p).2, hc _ (nx^[i] p).2, ?_⟩⟩
  simp only [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
  exact hnx _
/-- Theorem 1 -/
theorem blind_cycles {S : Finset W} {V : W → Finset W} {K : W → Finset C} (hr : ∀ w ∈ S, w ∈ V w) :
    [∀ A ⊆ S, SafeAll A V K, Top S V K, ¬ BlindCycle S V K, Ordered S V K].TFAE := by
  tfae_have 1 ↔ 2 := hereditary hr
  tfae_have 2 → 4 := top_ordered
  tfae_have 4 → 2 := fun h => by
    choose rk inj ord using h
    refine of_rank rk fun c w hw x hx a b le => ?_
    rcases le.lt_or_eq with l | e
    · exact ord c w hw x hx a b l
    · rw [inj c ⟨hx, b⟩ ⟨hw, a⟩ e]; exact hr w hw
  tfae_have 3 → 2 := fun h => by by_contra n; exact h (cycle_of_not_top n)
  tfae_have 2 → 3 := fun h ⟨c, g, f, pos, _, cy⟩ => by
    obtain ⟨t, ht, top⟩ := h c ((range g).image f) (fun w hw => by obtain ⟨i, hi, rfl⟩ := mem_image.1 hw; exact (cy i (mem_range.1 hi)).1)
      ⟨f 0, mem_image_of_mem f (mem_range.2 pos)⟩ fun w hw => by obtain ⟨i, hi, rfl⟩ := mem_image.1 hw; exact (cy i (mem_range.1 hi)).2.1
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
    exact (cy i (mem_range.1 hi)).2.2 (top _ (mem_image_of_mem f (mem_range.2 (Nat.mod_lt _ pos))))
  tfae_finish

/-- Theorem 3(b), with its hypothesis on blind cycles -/
theorem closed_exits {L : Type} (s : Sys L W C) {l S} (hs : s.Sound l) (hc : s.Closed l S)
    (free : ∀ (f : W → Cert W C) (A : Finset W), (∀ w ∈ A, s.valid l (f w) ∧ (f w).w = w) → ¬ BlindCycle A (fun w => (f w).V) (fun w => (f w).K))
    (M : Finset C) (hM : ∀ c, s.src c = none → s.val c ≠ 0 → c ∈ M) : ∑ w ∈ S, s.outflow w ≤ ∑ c ∈ M, s.val c :=
  closed_solvent s hs (fun f A h => by by_contra n; exact free f A h (cycle_of_not_top n)) hc M hM

/-- A ledger that rejects by keys, along one chain. At height t the chain holds the writes `chain t`, the writes in `next t`
are each acceptable alone in block t + 1, and two of them are accepted together when their keys at t are disjoint. -/
structure KeyLedger (W C T : Type) [DecidableEq W] [DecidableEq C] where
  V : W → Finset W
  K : W → Finset C
  chain : ℕ → Finset W
  next : ℕ → Set W
  keysAt : ℕ → W → Finset T
  named : W → Finset T
  named_all : ∀ t w, w ∈ next t → keysAt t w ⊆ named w
  unseen : ∀ t, ∀ w ∈ next t, ∀ x, x ∈ chain t ∨ x ∈ next t → w ∈ V x → x = w
  solvent : ∀ t, ∀ x ∈ next t, ∀ y ∈ next t, Disjoint (keysAt t x) (keysAt t y) → SafeAll (insert x (insert y (chain t))) V K
variable {T : Type} [DecidableEq T]
/-- Corollary 2(a) -/
theorem KeyLedger.share (L : KeyLedger W C T) {t x y c} (hx : x ∈ L.next t) (hy : y ∈ L.next t) (ne : x ≠ y) (cx : c ∈ L.K x) (cy : c ∈ L.K y) :
    ¬ Disjoint (L.keysAt t x) (L.keysAt t y) := fun d => by
  have mem : ∀ w ∈ insert x (insert y (L.chain t)), w ∈ L.chain t ∨ w ∈ L.next t := by
    intro w hw; simp only [mem_insert] at hw; rcases hw with rfl | rfl | h <;> simp [*]
  exact prefix_mints (x := x) (y := y) (c := c) (by simp) (by simp) ne cy (fun h => ne (L.unseen t x hx y (.inr hy) h).symm)
    (fun w hw h => L.unseen t y hy w (mem w hw) h) (fun w hw h => L.unseen t x hx w (mem w hw) h ▸ cx) (L.solvent t x hx y hy d)
/-- Epochs have E blocks. The notes in N stay unspent along the chain, each can be spent alone at every anchor from `since` on,
and a spend of notes in N stays acceptable until the end of the epoch after its anchor's. -/
structure Epochs (L : KeyLedger W C T) (E since : ℕ) (N : Finset C) where
  anchor : W → ℕ
  alone : C → ℕ → W
  alone_K : ∀ r h, L.K (alone r h) = {r}
  alone_anchor : ∀ r h, anchor (alone r h) = h
  lives : ∀ w t, L.K w ⊆ N → since ≤ anchor w → anchor w ≤ t → (t + 1) / E ≤ anchor w / E + 1 → w ∈ L.next t
theorem div_step {E e : ℕ} (hE : 0 < E) : (e + 1) * E / E = e + 1 ∧ ((e + 1) * E - 1) / E = e :=
  ⟨Nat.mul_div_cancel _ hE, by rw [Nat.div_eq_iff hE, Nat.succ_mul]; omega⟩
/-- Corollary 2(b): a spend of notes from before epoch e + 1, anchored in that epoch before its last block -/
theorem two_keys (L : KeyLedger W C T) {E since e : ℕ} {N} (P : Epochs L E since N) (hE : 0 < E) (old : since < (e + 1) * E)
    (notes : ∀ x y, Disjoint (L.K x) (L.K y) → Disjoint (L.named x) (L.named y))
    (apart : ∀ x y, P.anchor x / E + 2 = P.anchor y / E → Disjoint (L.named x) (L.named y))
    {w} (hw : L.K w ⊆ N) (h1 : P.anchor w / E = e + 1) (h2 : (P.anchor w + 1) / E = e + 1) : 2 * (L.K w).card ≤ (L.named w).card := by
  have lo : (e + 1) * E ≤ P.anchor w := (Nat.le_div_iff_mul_le hE).1 h1.ge
  have hi : P.anchor w + 1 < (e + 2) * E := (Nat.div_lt_iff_lt_mul hE).1 (by omega)
  have two : ((e + 2) * E + 1) / E ≤ e + 2 := by
    have : (e + 2) * E = (e + 1) * E + E := Nat.succ_mul _ _
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hE).2 (by rw [show (e + 2).succ * E = (e + 2) * E + E from Nat.succ_mul _ _]; omega))
  have d1 := div_step (e := e) hE; have d2 : (e + 2) * E / E = e + 2 := Nat.mul_div_cancel _ hE
  let at' : Bool → ℕ := fun b => if b then (e + 2) * E else (e + 1) * E - 1
  have := keys (L.K w ×ˢ (univ : Finset Bool)) (fun i => L.named (P.alone i.1 (at' i.2))) (L.named w) ?_ ?_
  · simpa [Nat.mul_comm] using this
  · rintro ⟨r, a⟩ - ⟨s, b⟩ - ne
    by_cases q : r = s
    · subst q
      cases a <;> cases b <;> simp at ne
      · exact apart _ _ (by simp [P.alone_anchor, at', d1.2, d2])
      · exact (apart _ _ (by simp [P.alone_anchor, at', d1.2, d2])).symm
    · exact notes _ _ (by simpa [P.alone_K] using q)
  · rintro ⟨r, b⟩ hr d
    have hr := (mem_product.1 hr).1
    have sub : ∀ h, L.K (P.alone r h) ⊆ N := fun h => by simpa [P.alone_K] using hw hr
    have use : ∀ t, w ∈ L.next t → P.alone r (at' b) ∈ L.next t → w ≠ P.alone r (at' b) → False := fun t a1 a2 ne =>
      L.share a1 a2 ne hr (by simp [P.alone_K]) (d.mono (L.named_all t _ a1) (L.named_all t _ a2))
    cases b
    · exact use (P.anchor w) (P.lives _ _ hw (by omega) le_rfl (by omega))
        (P.lives _ _ (sub _) (by simp [P.alone_anchor, at']; omega) (by simp [P.alone_anchor, at']; omega) (by simp [P.alone_anchor, at', d1.2, h2]))
        fun q => by have := congrArg P.anchor q; simp [P.alone_anchor, at'] at this; omega
    · exact use ((e + 2) * E) (P.lives _ _ hw (by omega) (by omega) (by omega))
        (P.lives _ _ (sub _) (by simp [P.alone_anchor, at']; omega) (by simp [P.alone_anchor, at']) (by simp [P.alone_anchor, at', d2]; omega))
        fun q => by have := congrArg P.anchor q; simp [P.alone_anchor, at'] at this; omega
/-- If every spend of the note r names one key, a spend anchored in epoch e names the key of the spend at the
first anchor of epoch e + 1. -/
theorem next_key (L : KeyLedger W C T) {E since : ℕ} {N} (P : Epochs L E since N) (hE : 2 ≤ E) {r} (hr : r ∈ N) (key : W → T)
    (single : ∀ w, L.K w = {r} → L.named w = {key w}) {w e} (hw : L.K w = {r}) (old : since ≤ P.anchor w) (he : P.anchor w / E = e) :
    key w = key (P.alone r ((e + 1) * E)) := by
  have d : (e + 1) * E / E = e + 1 := Nat.mul_div_cancel _ (by omega)
  have lt : P.anchor w < (e + 1) * E := (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
  have nx : ((e + 1) * E + 1) / E ≤ e + 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [show (e + 1).succ * E = (e + 1) * E + E from Nat.succ_mul _ _]; omega))
  have a1 := P.lives w ((e + 1) * E) (by simpa [hw]) old lt.le (by omega)
  have a2 := P.lives (P.alone r ((e + 1) * E)) ((e + 1) * E) (by simpa [P.alone_K]) (by rw [P.alone_anchor]; omega) (by rw [P.alone_anchor]) (by rw [P.alone_anchor]; omega)
  by_contra ne
  refine L.share a1 a2 (fun q => ne (by rw [← q])) (c := r) (by simp [hw]) (by simp [P.alone_K]) (Disjoint.mono (L.named_all _ _ a1) (L.named_all _ _ a2) ?_)
  rw [single w hw, single _ (P.alone_K _ _)]; simpa using ne
/-- Corollary 2(c): any two spends of the note name the same key, whatever their epochs -/
theorem one_key (L : KeyLedger W C T) {E since : ℕ} {N} (P : Epochs L E since N) (hE : 2 ≤ E) {r} (hr : r ∈ N) (key : W → T)
    (single : ∀ w, L.K w = {r} → L.named w = {key w}) {w x} (hw : L.K w = {r}) (hx : L.K x = {r})
    (ow : since ≤ P.anchor w) (ox : since ≤ P.anchor x) : key w = key x := by
  have far : ∀ w, L.K w = {r} → since ≤ P.anchor w → ∀ m, key w = key (P.alone r ((P.anchor w / E + m + 1) * E)) := fun w hw ow m => by
    induction m with
    | zero => exact next_key L P hE hr key single hw ow rfl
    | succ m ih =>
      have : P.anchor w < (P.anchor w / E + m + 1) * E := (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
      exact ih.trans (next_key L P hE hr key single (P.alone_K _ _) (by rw [P.alone_anchor]; omega)
        (by rw [P.alone_anchor]; exact Nat.mul_div_cancel _ (by omega)))
  rw [far w hw ow (P.anchor x / E), far x hx ox (P.anchor w / E), Nat.add_comm (P.anchor w / E)]

/-- The ledger with two nullifiers per input, on a chain where no note is spent: a write is a set of notes and an anchor. -/
def pairs (E : ℕ) : KeyLedger (Finset ℕ × ℕ) ℕ (ℕ × ℕ) where
  V w := {w}
  K w := w.1
  chain _ := ∅
  next t := {w | w.2 ≤ t ∧ (t + 1) / E ≤ w.2 / E + 1}
  keysAt _ w := w.1 ×ˢ {w.2 / E, w.2 / E + 1}
  named w := w.1 ×ˢ {w.2 / E, w.2 / E + 1}
  named_all _ _ _ := Subset.refl _
  unseen _ _ _ _ _ h := (mem_singleton.1 h).symm
  solvent t x hx y hy d := by
    refine (hereditary (S := insert x (insert y ∅)) (by simp)).2 (of_rank (fun _ _ => 0) fun c w hw z hz a b _ => ?_) _ (Subset.refl _)
    have near : ∀ u v : Finset ℕ × ℕ, u.2 ≤ t → (t + 1) / E ≤ v.2 / E + 1 → u.2 / E ≤ v.2 / E + 1 :=
      fun u v h1 h2 => (Nat.div_le_div_right (h1.trans (Nat.le_succ t))).trans h2
    have no : c ∈ x.1 → c ∈ y.1 → False := fun p q => by
      have := near x y hx.1 hy.2; have := near y x hy.1 hx.2
      exact not_disjoint_iff.2 ⟨(c, max (x.2 / E) (y.2 / E)), by simp [p]; omega, by simp [q]; omega⟩ d
    simp only [insert_empty_eq, mem_insert, mem_singleton] at hw hz ⊢
    rcases hw with rfl | rfl <;> rcases hz with rfl | rfl <;> first | rfl | exact (no a b).elim | exact (no b a).elim
def pairsEpochs (E : ℕ) (N : Finset ℕ) : Epochs (pairs E) E 0 N := ⟨Prod.snd, fun r h => ({r}, h), fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ a b => ⟨a, b⟩⟩
/-- It meets the hypotheses of `two_keys`, and attains the bound. -/
theorem pairs_attain (E : ℕ) : (∀ N, Nonempty (Epochs (pairs E) E 0 N)) ∧ (∀ x y, Disjoint ((pairs E).K x) ((pairs E).K y) → Disjoint ((pairs E).named x) ((pairs E).named y)) ∧
    (∀ x y : Finset ℕ × ℕ, x.2 / E + 2 = y.2 / E → Disjoint ((pairs E).named x) ((pairs E).named y)) ∧
    ∀ w, ((pairs E).named w).card = 2 * ((pairs E).K w).card :=
  ⟨fun N => ⟨pairsEpochs E N⟩, fun _ _ h => disjoint_product.2 (.inl h), fun _ _ h => disjoint_product.2 (.inr (by simp; omega)), fun w => by simp [pairs, Nat.mul_comm]⟩
/-- The ledger with one fixed nullifier per input. -/
def fixed (E : ℕ) : KeyLedger (Finset ℕ × ℕ) ℕ ℕ :=
  { pairs E with
    keysAt := fun _ w => w.1
    named := fun w => w.1
    named_all := fun _ _ _ => Subset.refl _
    solvent := fun t x hx y hy d => (pairs E).solvent t x hx y hy (disjoint_product.2 (.inl d)) }
/-- It meets the hypotheses of `one_key`. -/
theorem fixed_single (E r : ℕ) : Nonempty (Epochs (fixed E) E 0 {r}) ∧ ∀ w, (fixed E).K w = {r} → (fixed E).named w = {w.1.sup id} :=
  ⟨⟨⟨Prod.snd, fun r h => ({r}, h), fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ a b => ⟨a, b⟩⟩⟩, fun w h => by
    have h : w.1 = {r} := h
    simp [fixed, h]⟩

/-- Writes that see only themselves, each with one certificate. Write w emits the credit some w, of value v, and none is a mint of 5. -/
def alone {n : ℕ} (K : Fin n → Finset (Option (Fin n))) (v : ℕ) (exit : Fin n → ℕ) : Sys Unit (Fin n) (Option (Fin n)) where
  le _ _ := True
  valid _ a := a.V = {a.w} ∧ a.K = K a.w
  stable _ h := h
  src := id
  val c := if c = none then 5 else v
  outflow := exit
  emits w := {some w}
  emits_src _ _ := mem_singleton
theorem alone_sound {n K v exit} (h : ∀ w, exit w + v ≤ ∑ c ∈ K w, (alone (n := n) K v exit).val c) :
    (alone K v exit).Sound () ∧ (alone K v exit).Closed () univ := by
  refine ⟨fun a ⟨p, q⟩ => ⟨by simp [p], fun B hB _ => ?_⟩, fun w _ => ⟨⟨w, {w}, K w⟩, ⟨rfl, rfl⟩, rfl, fun _ _ _ _ => mem_univ _⟩⟩
  rw [p] at hB
  refine (sum_le_sum_of_subset hB).trans ?_
  rw [q, sum_singleton]
  simpa [Sys.out, alone] using h a.w
/-- Three parties each pay the next 10 from what they receive, and the first takes out the mint. -/
def ring := alone (n := 3) (fun w => if w = 0 then {none, some 2} else {some (w - 1)}) 10 fun w => if w = 0 then 5 else 0
/-- The hypotheses of `closed_exits` hold for this cycle of funding, and the bound is attained. -/
theorem ring_exits : ring.Sound () ∧ ring.Closed () univ ∧
    (∀ (f : Fin 3 → Cert _ _) (A : Finset _), (∀ w ∈ A, ring.valid () (f w) ∧ (f w).w = w) → ¬ BlindCycle A (fun w => (f w).V) fun w => (f w).K) ∧
    ∑ w, ring.outflow w = ring.val none := by
  refine ⟨(alone_sound (by decide)).1, (alone_sound (by decide)).2, fun f A h ⟨c, g, s, pos, _, cy⟩ => ?_, by decide⟩
  obtain ⟨a, b, d⟩ := cy 0 pos
  obtain ⟨a', b', -⟩ := cy _ (Nat.mod_lt (0 + 1) pos)
  beta_reduce at b b' d
  rw [(h _ a).1.2, (h _ a).2] at b; rw [(h _ a').1.2, (h _ a').2] at b'; rw [(h _ a).1.1, (h _ a).2, mem_singleton] at d
  generalize s 0 = x at *; generalize s ((0 + 1) % g) = y at *
  revert b b' d; clear * -; revert c x y; decide
/-- With a blind pair, a sound log and a closed set exit twice the mint. -/
theorem twins_mint : let s := alone (n := 2) (fun _ => {none}) 0 fun _ => 5
    s.Sound () ∧ s.Closed () univ ∧ ∑ w, s.outflow w = 2 * s.val none :=
  ⟨(alone_sound (by decide)).1, (alone_sound (by decide)).2, by decide⟩
#print axioms fixed_single
#print axioms ring_exits
#print axioms twins_mint
#print axioms one_key
#print axioms pairs_attain
#print axioms blind_cycles
#print axioms two_keys
end WriteSolvency
