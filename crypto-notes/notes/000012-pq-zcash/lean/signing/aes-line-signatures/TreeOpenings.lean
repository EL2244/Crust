import ProbabilisticCore
/-! Openings with wildcards, Reach, undo_link, list sizes. -/
open Finset BigOperators
namespace OracleChains
set_option linter.unusedSectionVars false

def Le {α : Type} (s : Set α) (n : ℕ) : Prop := ∃ T : Finset α, T.card ≤ n ∧ ∀ a ∈ s, a ∈ T
lemma Le.mono {α : Type} {s t : Set α} {n m} (h : Le t n) (e : s ⊆ t) (e' : n ≤ m) : Le s m :=
  h.imp fun _ q => ⟨q.1.trans e', fun a ha => q.2 a (e ha)⟩
lemma Le.union {α : Type} {s t : Set α} {n m} : Le s n → Le t m → Le (s ∪ t) (n + m) := by
  classical
  exact fun ⟨S, a, b⟩ ⟨T, c, d⟩ => ⟨S ∪ T, (card_union_le _ _).trans (add_le_add a c),
    fun x hx => mem_union.2 (hx.imp (b x) (d x))⟩
lemma Le.image {α β : Type} {s : Set α} {n} (f : α → β) : Le s n → Le (f '' s) n := by
  classical
  exact fun ⟨S, a, b⟩ => ⟨S.image f, card_image_le.trans a, fun _ ⟨x, hx, e⟩ => mem_image.2 ⟨x, b x hx, e⟩⟩
lemma Le.bi {α ι : Type} (T : Finset ι) (s : ι → Set α) (n : ι → ℕ) (h : ∀ i, Le (s i) (n i)) :
    Le {a | ∃ i ∈ T, a ∈ s i} (∑ i ∈ T, n i) := by
  classical
  choose S a b using h
  exact ⟨T.biUnion S, card_biUnion_le.trans (sum_le_sum fun i _ => a i),
    fun x ⟨i, hi, hx⟩ => mem_biUnion.2 ⟨i, hi, b i x hx⟩⟩
lemma Le.bi' {α ι : Type} {t : Set ι} {m n : ℕ} (ht : Le t m) (s : ι → Set α) (h : ∀ i, Le (s i) n) :
    Le {a | ∃ i ∈ t, a ∈ s i} (m * n) := by
  obtain ⟨T, a, b⟩ := ht
  exact (Le.bi T s _ h).mono (fun x ⟨i, hi, hx⟩ => ⟨i, b i hi, hx⟩)
    (by simpa using Nat.mul_le_mul_right n a)
lemma Le.fin {α : Type} (T : Finset α) : Le (↑T : Set α) T.card := ⟨T, le_rfl, fun _ h => h⟩
lemma Le.exact {α : Type} {s : Set α} {n} : Le s n → ∃ T : Finset α, T.card ≤ n ∧ ∀ a, a ∈ T ↔ a ∈ s := by
  classical
  exact fun ⟨S, a, b⟩ => ⟨S.filter (· ∈ s), (card_filter_le _ _).trans a, fun x => by simpa using b x⟩

/-- h levels, the lowest c carry data (leaf calls); ad p l = address at level l above position p -/
structure Tr (Ad Pay Dt Lb Pos Y : Type) where
  h : ℕ
  c : ℕ
  c0 : 0 < c
  ch : c ≤ h
  ad : Pos → ℕ → Ad
  lvl : Ad → Fin h
  hl : ∀ p l, l < h → (lvl (ad p l)).1 = l
  up : ∀ {p p' l}, ad p l = ad p' l → ad p (l + 1) = ad p' (l + 1)
  slot : Pay → Ad → Lb
  dt : ℕ → Pay → Dt
  lab : Ad → Y → Lb
  k : ℕ → ℕ
  k1 : ∀ l, 1 ≤ k l
  Ar : ℕ → ℕ
  hAr : ∀ l a, Le {p | ad p l = a} (Ar l)
  WW : Finset (Pos × List Dt)
  hWW : ∀ p w pay, w = [] ∨ (p, w) ∈ WW → w.length < c → (p, dt w.length pay :: w) ∈ WW

namespace Tr
variable {Ad Pay Dt Lb Pos Y X : Type} (T : Tr Ad Pay Dt Lb Pos Y)
local notation "Log" => List (((Ad × Pay) ⊕ X) × Y)
local notation "Wd" => Finset (Pos × List Dt)
open Sum

def ext (l : ℕ) (pay : Pay) (w : List Dt) : List Dt := if l < T.c then T.dt l pay :: w else w
/-- data w (top call first) read below the slot map s of a level-l input -/
inductive Op (D : Log) (V : Wd) (p : Pos) : ℕ → (Ad → Lb) → List Dt → Prop
  | zero (s) : Op D V p 0 s []
  | wild {w} (s) : (p, w) ∈ V → w.length < T.c → Op D V p w.length s w
  | step {l s pay y w} : (inl (T.ad p l, pay), y) ∈ D → T.lab (T.ad p l) y = s (T.ad p l) →
      Op D V p l (T.slot pay) w → Op D V p (l + 1) s (T.ext l pay w)
def Lam (D : Log) (V : Wd) (root : Ad → Lb) : Set (Pos × List Dt) :=
  {a | (a ∈ V ∧ a.2.length = T.c) ∨ T.Op D V a.1 T.h root a.2}
/-- slot maps reached from the roots -/
inductive Up (D : Log) (root : Ad → Lb) (p : Pos) : ℕ → (Ad → Lb) → Prop
  | top : Up D root p T.h root
  | step {l s pay y} : Up D root p (l + 1) s → (inl (T.ad p l, pay), y) ∈ D →
      T.lab (T.ad p l) y = s (T.ad p l) → Up D root p l (T.slot pay)
def Att (D : Log) (root : Ad → Lb) (a : Ad) (y : Y) : Prop :=
  ∃ p s, T.ad p (T.lvl a) = a ∧ T.Up D root p (T.lvl a + 1) s ∧ T.lab a y = s a
def Om (D : Log) (V : Wd) (a : Ad) (pay : Pay) : Set (Pos × List Dt) :=
  {b | ∃ w, T.ad b.1 (T.lvl a) = a ∧ T.Op D V b.1 (T.lvl a) (T.slot pay) w ∧ b.2 = T.ext (T.lvl a) pay w}

variable {T}
lemma Op.mono {D D' : Log} {V V' : Wd} (hD : ∀ z y, (inl z, y) ∈ D → (inl z, y) ∈ D') (hV : V ⊆ V')
    {p l s w} (h : T.Op D V p l s w) : T.Op D' V' p l s w := by
  induction h with
  | zero s => exact .zero s
  | wild s a b => exact .wild s (hV a) b
  | step a b _ ih => exact .step (hD _ _ a) b ih
lemma Lam_mono {D D' : Log} {V V' : Wd} (hD : ∀ z y, (inl z, y) ∈ D → (inl z, y) ∈ D') (hV : V ⊆ V') (root) :
    T.Lam D V root ⊆ T.Lam D' V' root := fun _ h => h.imp (fun q => ⟨hV q.1, q.2⟩) (·.mono hD hV)
lemma Op.len {D : Log} {V p l s w} (h : T.Op D V p l s w) : w.length = min l T.c := by
  induction h with
  | zero s => simp
  | wild s a b => omega
  | step a b _ ih => unfold ext; split_ifs <;> (try simp only [List.length_cons]) <;> omega
lemma ext_wf {D : Log} {V p l s w} (h : T.Op D V p l s w) (ih : w = [] ∨ (p, w) ∈ T.WW) (pay) :
    (p, T.ext l pay w) ∈ T.WW := by
  have := h.len
  unfold ext; split_ifs with q
  · obtain rfl : l = w.length := by omega
    exact T.hWW _ _ _ ih q
  · refine ih.resolve_left ?_
    rintro rfl; have := T.c0; simp at *; omega
lemma Op.wf {D : Log} {V p l s w} (hV : V ⊆ T.WW) (h : T.Op D V p l s w) : w = [] ∨ (p, w) ∈ T.WW := by
  induction h with
  | zero s => exact .inl rfl
  | wild s a b => exact .inr (hV a)
  | step a b h ih => exact .inr (ext_wf h ih _)
lemma Up.congr {D : Log} {root p p' l s} (h : T.Up D root p l s) (e : T.ad p l = T.ad p' l) :
    T.Up D root p' l s := by
  induction h with
  | top => exact .top
  | step _ a b ih => exact .step (ih (T.up e)) (e ▸ a) (e ▸ b)

lemma step_class_open {D : Log} {V V' : Wd} {a pay y root} (h1 : V ⊆ V') (h2 : ∀ b ∈ T.Om D V a pay, b ∈ V')
    {p l s w} (h : T.Op ((inl (a, pay), y) :: D) V p l s w) (hl : l ≤ T.h) :
    T.Op D V p l s w ∨ ((T.lvl a).1 < l ∧ (T.Up D root p l s → T.Att D root a y) ∧
      (((p, w) ∈ V' ∧ w.length = T.c ∧ T.c ≤ l) ∨ T.Op D V' p l s w)) := by
  induction h with
  | zero s => exact .inl (.zero s)
  | wild s a b => exact .inl (.wild s a b)
  | @step l s pay' y' w m b _ ih =>
    rcases List.mem_cons.1 m with e | m
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (T.ad p l = a ∧ pay' = pay) ∧ y' = y := by simpa using e
      have e := T.hl p l hl
      have o := (ih (by omega)).resolve_right fun q => by omega
      have m := h2 (p, T.ext l pay' w) ⟨w, by rw [e], by rwa [e], by rw [e]⟩
      have n := (Op.step List.mem_cons_self b (o.mono (fun _ _ => List.mem_cons_of_mem _) subset_rfl)).len
      refine .inr ⟨by omega, fun u => ⟨p, s, by rw [e], by rwa [e], b⟩, ?_⟩
      by_cases q : T.c ≤ l + 1
      · exact .inl ⟨m, by omega, q⟩
      · exact .inr ((show (T.ext l pay' w).length = l + 1 by omega) ▸ Op.wild s m (by omega))
    · refine (ih (by omega)).imp (.step m b) fun ⟨q1, q2, q3⟩ =>
        ⟨by omega, fun u => q2 (.step u m b), q3.imp (fun q => ?_) (.step m b)⟩
      rw [ext, if_neg (by omega)]; exact ⟨q.1, q.2.1, by omega⟩

lemma ext_last {l pay} {w : List Dt} (h : w ≠ []) :
    T.ext l pay w ≠ [] ∧ (T.ext l pay w).getLast? = w.getLast? := by
  unfold ext; split_ifs
  · cases w <;> simp_all [List.getLast?_cons_cons]
  · exact ⟨h, rfl⟩
lemma Up.extend {D : Log} {e V root p l s} (u : T.Up D root p l s) : ∀ w ≠ [], T.Op (e :: D) V p l s w →
    ∃ w', T.Op (e :: D) V p T.h root w' ∧ w'.getLast? = w.getLast? := by
  induction u with
  | top => exact fun w _ h => ⟨w, h, rfl⟩
  | step _ a b ih =>
    intro w hw h
    obtain ⟨w', h1, h2⟩ := ih _ (ext_last hw).1 (.step (List.mem_cons_of_mem _ a) b h)
    exact ⟨w', h1, h2.trans (ext_last hw).2⟩

/-- **undo_link.** V' = V + Om does not depend on y or on the roots.  Either Lam is unchanged, or z attaches,
Lam_t(V) ⊆ Lam_(t-1)(V'), and every (position, call-0 data) of the latter occurs in the former. -/
theorem undo_link {D : Log} {V V' : Wd} {a pay} (hV : ∀ b, b ∈ V' ↔ b ∈ V ∨ b ∈ T.Om D V a pay) (y root) :
    T.Lam ((inl (a, pay), y) :: D) V root = T.Lam D V root ∨ (T.Att D root a y ∧
      T.Lam ((inl (a, pay), y) :: D) V root ⊆ T.Lam D V' root ∧ ∀ b ∈ T.Lam D V' root,
        ∃ w, (b.1, w) ∈ T.Lam ((inl (a, pay), y) :: D) V root ∧ w.getLast? = b.2.getLast?) := by
  have h1 : V ⊆ V' := fun b h => (hV b).2 (.inl h)
  have a1 := fun p w => step_class_open (y := y) (root := root) h1 (fun b h => (hV b).2 (.inr h)) (p := p) (l := T.h)
    (s := root) (w := w)
  have up := Lam_mono (T := T) (D := D) (D' := (inl (a, pay), y) :: D)
    (fun _ _ => List.mem_cons_of_mem _) (subset_refl V) root
  by_cases hA : T.Att D root a y
  swap
  · exact .inl (Set.Subset.antisymm (fun b h => h.imp_right fun o =>
      (a1 _ _ o le_rfl).resolve_right fun q => hA (q.2.1 .top)) up)
  have om : ∀ b ∈ T.Om D V a pay, b.2 ≠ [] ∧
      ∃ w, (b.1, w) ∈ T.Lam ((inl (a, pay), y) :: D) V root ∧ w.getLast? = b.2.getLast? := by
    rintro ⟨p, _⟩ ⟨w, e, o, rfl⟩
    obtain ⟨p', s, e', u, b⟩ := hA
    have o' : T.Op ((inl (a, pay), y) :: D) V p (T.lvl a + 1) s _ := Op.step (y := y)
      (by rw [e]; exact List.mem_cons_self) (by rwa [e])
      (o.mono (fun _ _ => List.mem_cons_of_mem _) subset_rfl)
    have n : T.ext (T.lvl a) pay w ≠ [] := fun q => by
      have := o'.len; have := T.c0; simp [q] at *; omega
    obtain ⟨w', q1, q2⟩ := (u.congr (T.up (e'.trans e.symm))).extend _ n o'
    exact ⟨n, w', .inr q1, q2⟩
  have b1 : ∀ {p l s w}, T.Op D V' p l s w → T.Op D V p l s w ∨ (w ≠ [] ∧
      ∃ w', (p, w') ∈ T.Lam ((inl (a, pay), y) :: D) V root ∧ w'.getLast? = w.getLast?) := by
    intro p l s w h
    induction h with
    | zero s => exact .inl (.zero s)
    | wild s m b => exact ((hV _).1 m).imp (.wild s · b) (om _)
    | step m b _ ih =>
      exact ih.imp (.step m b) fun ⟨n, w', q1, q2⟩ => ⟨(ext_last n).1, w', q1, q2.trans (ext_last n).2.symm⟩
  refine .inr ⟨hA, ?_, ?_⟩
  · rintro b (h | h)
    · exact .inl ⟨h1 h.1, h.2⟩
    · rcases a1 _ _ h le_rfl with o | ⟨-, -, o | o⟩
      exacts [.inr (o.mono (fun _ _ => id) h1), .inl ⟨o.1, o.2.1⟩, .inr o]
  · rintro b (h | h)
    · rcases (hV _).1 h.1 with m | m
      exacts [⟨_, .inl ⟨m, h.2⟩, rfl⟩, (om _ m).2]
    · rcases b1 h with o | o
      exacts [⟨_, up (.inr o), rfl⟩, o.2]

/-! ### counting without Triple -/
open Classical in
variable (T) in
/-- payloads of the entries with address a and label b -/
noncomputable def pre (a : Ad) (b : Lb) : Log → List Pay
  | [] => []
  | (inl z, y) :: D => if z.1 = a ∧ T.lab a y = b then z.2 :: pre a b D else pre a b D
  | (inr _, _) :: D => pre a b D
variable (T) in
/-- at most k entries share an address and a label; k = 2 for the line signature -/
def NoTriple (D : Log) : Prop := ∀ a b, (T.pre a b D).length ≤ T.k (T.lvl a)
lemma pre_mono (a b e) (D : Log) : (T.pre a b D).Sublist (T.pre a b (e :: D)) := by
  obtain ⟨z | z, y⟩ := e <;> rw [pre]
  split_ifs <;> simp
lemma NoTriple.tail {e} {D : Log} (h : T.NoTriple (e :: D)) : T.NoTriple D :=
  fun a b => (pre_mono a b e D).length_le.trans (h a b)
lemma mem_pre {a pay y} {D : Log} (h : (inl (a, pay), y) ∈ D) : pay ∈ T.pre a (T.lab a y) D := by
  induction D with
  | nil => simp at h
  | cons e D ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [pre]
    · exact (pre_mono ..).subset (ih h)
lemma NoTriple.le {D : Log} (h : T.NoTriple D) (p l) (hl : l < T.h) (b) :
    Le {pay | ∃ y, (inl (T.ad p l, pay), y) ∈ D ∧ T.lab (T.ad p l) y = b} (T.k l) := by
  classical
  refine ⟨(T.pre (T.ad p l) b D).toFinset, (List.toFinset_card_le _).trans ?_, ?_⟩
  · simpa [T.hl p l hl] using h (T.ad p l) b
  · rintro pay ⟨y, m, rfl⟩; exact List.mem_toFinset.2 (mem_pre m)

variable (T) in
def kk (i j : ℕ) : ℕ := ∏ l ∈ Ico i j, T.k l
lemma kk_pos (i j) : 1 ≤ T.kk i j := one_le_prod' fun l _ => T.k1 l

lemma Up_le {D : Log} (h : T.NoTriple D) (root p) (i l) (e : l + i = T.h) :
    Le {s | T.Up D root p l s} (T.kk l T.h) := by
  have hle : ∀ {l s}, T.Up D root p l s → l ≤ T.h := fun u => by induction u <;> omega
  induction i generalizing l with
  | zero =>
    refine ⟨{root}, kk_pos _ _, fun s u => ?_⟩
    cases u with
    | top => simp
    | step u => have := hle u; omega
  | succ i ih =>
    refine (((ih (l + 1) (by omega)).bi' _ fun s => (h.le p l (by omega) (s (T.ad p l))).image T.slot).mono
      (fun s u => ?_) ?_)
    · cases u with
      | top => omega
      | step u a b => exact ⟨_, u, _, ⟨_, a, b⟩, rfl⟩
    · rw [kk, kk, prod_eq_prod_Ico_succ_bot (show l < T.h by omega), mul_comm]

/-- Reach(rho,a) has at most m_l values -/
lemma reach {D : Log} (h : T.NoTriple D) (root a) :
    ∃ B : Finset Lb, B.card ≤ T.kk (T.lvl a + 1) T.h ∧ ∀ y, T.Att D root a y → T.lab a y ∈ B := by
  by_cases q : ∃ p, T.ad p (T.lvl a) = a
  · obtain ⟨p, e⟩ := q
    obtain ⟨B, b1, b2⟩ := (Up_le h root p (T.h - (T.lvl a + 1)) (T.lvl a + 1)
      (by have := (T.lvl a).2; omega)).image (· a)
    exact ⟨B, b1, fun y ⟨p', s, e', u, b⟩ => b2 _ ⟨s, u.congr (T.up (e'.trans e.symm)), b.symm⟩⟩
  · exact ⟨∅, by simp, fun y ⟨p, _, e, _⟩ => absurd ⟨p, e⟩ q⟩

open Classical in
lemma Op_le {D : Log} (h : T.NoTriple D) (V : Wd) (p l) (hl : l ≤ T.h) (s) :
    Le {w | T.Op D V p l s w} (T.kk 0 l + (V.filter fun b =>
      (b.2.length < T.c ∧ b.1 = p) ∧ 0 < b.2.length ∧ b.2.length ≤ l).card * T.kk 1 l) := by
  induction l generalizing s with
  | zero => exact ⟨{[]}, le_add_right (kk_pos _ _), fun w o => by simpa using Op.len o⟩
  | succ l ih =>
    refine (((h.le p l hl (s (T.ad p l))).bi' _ fun pay => (ih (by omega) (T.slot pay)).image
      (T.ext l pay)).union ((Le.fin (V.filter fun b => (b.2.length < T.c ∧ b.1 = p) ∧
        b.2.length = l + 1)).image Prod.snd)).mono (fun w o => ?_) ?_
    · generalize e : l + 1 = n at o
      cases o with
      | zero => omega
      | wild _ a b => exact .inr ⟨(p, w), by simp [a, b, e], rfl⟩
      | step a b o => cases e; exact .inl ⟨_, ⟨_, a, b⟩, _, o, rfl⟩
    · rw [← card_filter_add_card_filter_not (s := V.filter fun b =>
        (b.2.length < T.c ∧ b.1 = p) ∧ 0 < b.2.length ∧ b.2.length ≤ l + 1) (·.2.length ≤ l),
        filter_filter, filter_filter, add_mul, mul_add, add_assoc]
      refine add_le_add (by rw [kk, kk, prod_Ico_succ_top l.zero_le, mul_comm]) (add_le_add ?_
        (le_trans (card_le_card (monotone_filter_right _ fun b _ q => ⟨⟨q.1, by omega⟩, by omega⟩))
          (Nat.le_mul_of_pos_right _ (kk_pos _ _))))
      rcases l.eq_zero_or_pos with rfl | l0
      · rw [filter_false_of_mem (by intro b _; omega)]; simp
      · rw [kk, kk, prod_Ico_succ_top l0, mul_comm, mul_assoc]
        exact Nat.mul_le_mul_right _
          (card_le_card (monotone_filter_right _ fun b _ q => ⟨⟨q.1, by omega⟩, by omega⟩))

lemma Ops_le {D : Log} (h : T.NoTriple D) (V : Wd) {P : Set Pos} {n u} (hP : Le P n)
    (hu : (V.filter (·.2.length < T.c)).card ≤ u) (l) (hl : l ≤ T.h) (s) :
    Le {b : Pos × List Dt | b.1 ∈ P ∧ T.Op D V b.1 l s b.2} (n * T.kk 0 l + u * T.kk 1 l) := by
  classical
  obtain ⟨S, s1, s2⟩ := hP
  refine (Le.bi S _ _ fun p => (Op_le h V p l hl s).image (p, ·)).mono
    (fun b q => ⟨b.1, s2 _ q.1, b.2, q.2, rfl⟩) ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul]
  gcongr
  refine le_trans (sum_le_sum fun p _ => card_le_card ?_) ((sum_card_fiberwise_eq_card_filter
    (V.filter (·.2.length < T.c)) S Prod.fst).trans_le ((card_filter_le _ _).trans hu))
  intro b; simp only [mem_filter]; tauto

open Classical in
variable (T) in
/-- wildcard sets with ≤ w full and ≤ u partial wildcards -/
noncomputable def cls (c : ℕ × ℕ) : Finset Wd := T.WW.powerset.filter fun V =>
  (V.filter fun b => ¬ b.2.length < T.c).card ≤ c.1 ∧ (V.filter (·.2.length < T.c)).card ≤ c.2
variable (T) in
/-- nx_l: Ar l * kk 0 l new wildcards plus kk 1 l per partial wildcard; they are full if T.c ≤ l + 1 -/
def nx (l : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if T.c ≤ l + 1 then (c.1 + (T.Ar l * T.kk 0 l + c.2 * T.kk 1 l), c.2)
  else (c.1, c.2 + (T.Ar l * T.kk 0 l + c.2 * T.kk 1 l))
lemma cls_mono {c c'} (h : c ≤ c') : T.cls c ⊆ T.cls c' := fun V => by
  simp only [cls, mem_filter]; exact fun q => ⟨q.1, q.2.1.trans h.1, q.2.2.trans h.2⟩
lemma cls_card (c) : (T.cls c).card ≤ (T.WW.card + 1) ^ (c.1 + c.2) := by
  classical
  have : T.cls c ⊆ (range (c.1 + c.2 + 1)).biUnion fun i => powersetCard i T.WW := fun V => by
    simp only [cls, mem_filter, mem_biUnion, mem_powersetCard, mem_powerset, mem_range]
    refine fun q => ⟨_, ?_, q.1, rfl⟩
    have := card_filter_add_card_filter_not (s := V) (·.2.length < T.c)
    omega
  rw [add_pow]
  refine (card_le_card this).trans (card_biUnion_le.trans (sum_le_sum fun i hi => ?_))
  rw [card_powersetCard, one_pow, mul_one]
  exact (Nat.choose_le_pow _ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by have := mem_range.1 hi; omega)))

/-- size clause of undo_link -/
theorem step_class_size {D : Log} (h : T.NoTriple D) {V c} (hV : V ∈ T.cls c) (a pay) :
    ∃ V' ∈ T.cls (T.nx (T.lvl a) c), ∀ b, b ∈ V' ↔ b ∈ V ∨ b ∈ T.Om D V a pay := by
  classical
  simp only [cls, mem_filter, mem_powerset] at hV ⊢
  obtain ⟨O, o1, o2⟩ := (((Ops_le h V (T.hAr (T.lvl a) a) hV.2.2 (T.lvl a) (T.lvl a).2.le (T.slot pay)).image
    fun b => (b.1, T.ext (T.lvl a) pay b.2)).mono (s := T.Om D V a pay)
    (by rintro ⟨p, _⟩ ⟨w, e, o, rfl⟩; exact ⟨(p, w), ⟨e, o⟩, rfl⟩) le_rfl).exact
  have ln : ∀ b ∈ O, b ∈ T.WW ∧ b.2.length = min ((T.lvl a).1 + 1) T.c := by
    rintro ⟨p, w'⟩ hb
    obtain ⟨w, e, o, rfl⟩ := (o2 _).1 hb
    refine ⟨ext_wf o (o.wf hV.1) _, ?_⟩
    have := o.len
    simp only [ext]; split_ifs <;> (try simp only [List.length_cons]) <;> omega
  refine ⟨V ∪ O, ⟨union_subset hV.1 fun b hb => (ln b hb).1, ?_⟩, by simp [o2]⟩
  have c1 := fun (q : Pos × List Dt → Prop) [DecidablePred q] => card_union_le (V.filter q) (O.filter q)
  have c2 := fun (q : Pos × List Dt → Prop) [DecidablePred q] => (card_filter_le O q).trans o1
  rw [filter_union, filter_union, nx]
  split_ifs with q
  · rw [filter_false_of_mem (s := O) (p := (·.2.length < T.c))
      (fun b hb => by have := (ln b hb).2; omega), union_empty]
    exact ⟨(c1 _).trans (add_le_add hV.2.1 (c2 _)), hV.2.2⟩
  · rw [filter_false_of_mem (s := O) (p := fun b => ¬ b.2.length < T.c)
      (fun b hb => by have := (ln b hb).2; omega), union_empty]
    exact ⟨hV.2.1, (c1 _).trans (add_le_add hV.2.2 (c2 _))⟩

/-- list size over a set of n positions (one tree): nL + w + u m_0 -/
theorem Lam_le {D : Log} (h : T.NoTriple D) {V c} (hV : V ∈ T.cls c) (root) {P : Set Pos} {n} (hP : Le P n) :
    Le {b | b ∈ T.Lam D V root ∧ b.1 ∈ P} (n * T.kk 0 T.h + c.1 + c.2 * T.kk 1 T.h) := by
  classical
  simp only [cls, mem_filter, mem_powerset] at hV
  refine ((Ops_le h V hP hV.2.2 _ le_rfl root).union (Le.fin (V.filter fun b => ¬ b.2.length < T.c))).mono
    ?_ (by have := hV.2.1; omega)
  rintro b ⟨q | q, r⟩
  exacts [.inr (by simp [q.1, q.2]), .inl ⟨r, q⟩]
#print axioms undo_link
#print axioms step_class_size
#print axioms Lam_le
#print axioms reach
end Tr
end OracleChains
