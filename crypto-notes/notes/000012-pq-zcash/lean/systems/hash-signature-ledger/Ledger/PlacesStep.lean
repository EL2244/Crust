import Ledger.LeakOffBadTerms
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup
/-! The places step: both sides of the common game have one law. -/
namespace Hide
open Finset
variable {N : Nat}
theorem avg_nonneg' {f : Nat → ℚ} (h : ∀ v, 0 ≤ f v) : 0 ≤ avg N f :=
  div_nonneg (sum_nonneg fun v _ => h v) (Nat.cast_nonneg _)
theorem avg_two (hN : 0 < N) {f g : Nat → ℚ} (h : ∀ v, f v + g v ≤ 1) : avg N f + avg N g ≤ 1 := by
  have : (0 : ℚ) < N := by exact_mod_cast hN
  rw [avg, avg, ← add_div, ← sum_add_distrib, div_le_one₀ this]
  simpa using sum_le_sum (s := range N) fun v _ => h v
theorem draws_nonneg {f} (h : ∀ c, 0 ≤ f c) : ∀ n c, 0 ≤ draws N n c f
  | 0, c => h c
  | n + 1, c => avg_nonneg' fun v => by split; exacts [le_rfl, draws_nonneg h n _]
theorem draws_two (hN : 0 < N) {f g} (h : ∀ c, f c + g c ≤ 1) : ∀ n c, draws N n c f + draws N n c g ≤ 1
  | 0, c => h c
  | n + 1, c => avg_two hN fun v => by split; exacts [by simp, draws_two hN h n _]
theorem Tr.ev_nonneg (s b : Bool) (t : Tr) (π) : 0 ≤ t.ev N s b π := by
  induction t generalizing π with
  | ret a => simp only [Tr.ev]; split <;> simp
  | coin k ih => exact avg_nonneg' fun v => ih v π
  | plan n m k ih => exact draws_nonneg (fun c => ih _) _ _
  | place p i k ih => exact ih _ _
  | kinds p m k ih => exact ih _ _
theorem Tr.ev_two (hN : 0 < N) (s : Bool) (t : Tr) (π) : t.ev N s true π + t.ev N s false π ≤ 1 := by
  induction t generalizing π with
  | ret a => cases a <;> simp [Tr.ev]
  | coin k ih => exact avg_two hN fun v => ih v π
  | plan n m k ih => exact draws_two hN (fun c => ih _) _ _
  | place p i k ih => exact ih _ _
  | kinds p m k ih => exact ih _ _

def Vec (N : Nat) : Nat → Finset (List Nat)
  | 0 => {[]} | n + 1 => (range N ×ˢ Vec N n).image fun x => x.1 :: x.2
theorem mem_Vec {n l} : l ∈ Vec N n ↔ l.length = n ∧ ∀ x ∈ l, x < N := by
  induction n generalizing l with
  | zero => cases l <;> simp [Vec]
  | succ n ih => cases l <;> simp [Vec, ih]; tauto
theorem draws_eq (f) : ∀ n c, c.Nodup → draws N n c f =
    (∑ l ∈ Vec N n, if (c ++ l).Nodup then f (c ++ l) else 0) / (N : ℚ) ^ n
  | 0, c, h => by simp [draws, Vec, h]
  | n + 1, c, h => by
    rw [draws, Vec, sum_image (by rintro ⟨⟩ _ ⟨⟩ _ e; simpa using e), sum_product, avg, pow_succ,
      ← div_div, sum_div (a := (N : ℚ) ^ n)]
    congr 1; apply sum_congr rfl; intro v _
    split
    · rename_i m
      rw [sum_eq_zero, zero_div]; intro l _
      exact if_neg fun d => (List.nodup_append.1 d).2.2 v m v (by simp) rfl
    · rename_i m
      rw [draws_eq f n _ (by
        rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb => by simp at hb; rintro rfl; exact m (hb ▸ ha)⟩)]
      simp

def relabel (σ : Equiv.Perm Nat) (c : List Nat) : List Nat := (List.range c.length).map fun i => c.getD (σ i) 0
def Keeps (σ : Equiv.Perm Nat) (n : Nat) : Prop := ∀ i, σ i < n ↔ i < n
theorem Keeps.symm {σ n} (h : Keeps σ n) : Keeps σ.symm n := fun i => by rw [← h]; simp
@[simp] theorem relabel_len (σ c) : (relabel σ c).length = c.length := by simp [relabel]
theorem relabel_get {σ c i} (h : i < c.length) : (relabel σ c).getD i 0 = c.getD (σ i) 0 := by
  simp [relabel, List.getD, h]
theorem relabel_inv {σ c} (h : Keeps σ c.length) : relabel σ.symm (relabel σ c) = c := by
  apply List.ext_getElem (by simp); intro i h1 h2
  have := relabel_get (σ := σ.symm) (c := relabel σ c) (i := i) (by simpa)
  rw [relabel_get ((h.symm i).2 h2)] at this
  simpa [List.getD, h1, h2] using this
theorem range_perm {σ n} (h : Keeps σ n) : ((List.range n).map σ).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.map σ.injective) List.nodup_range).2
  intro a; simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, e⟩ => e ▸ (h i).2 hi, fun ha => ⟨σ.symm a, (h.symm a).2 ha, by simp⟩⟩
theorem relabel_perm {σ c} (h : Keeps σ c.length) : (relabel σ c).Perm c := by
  have := (range_perm h).map fun i => c.getD i 0
  rw [List.map_map] at this
  refine this.trans (.of_eq ?_)
  apply List.ext_getElem (by simp); intro i h1 h2; simp [List.getD, h2]
theorem perm_perm (c) : (perm c).Perm (List.range c.length) := List.perm_insertionSort _ _
theorem perm_sorted (c : List Nat) : (perm c).Pairwise fun i j => c.getD i 0 ≤ c.getD j 0 :=
  @List.pairwise_insertionSort _ (fun i j => c.getD i 0 ≤ c.getD j 0) _ ⟨fun _ _ => Nat.le_total _ _⟩ ⟨fun _ _ _ => Nat.le_trans⟩ _
theorem perm_relabel {σ c} (h : Keeps σ c.length) (d : c.Nodup) : (perm (relabel σ c)).map σ = perm c := by
  have p : ((perm (relabel σ c)).map σ).Perm (perm c) :=
    (((perm_perm _).map σ).trans (by simpa using range_perm h)).trans (perm_perm c).symm
  refine p.eq_of_pairwise (le := fun i j => c.getD i 0 ≤ c.getD j 0) ?_ ?_ (perm_sorted c)
  · intro a b ha hb h1 h2
    have ha := List.mem_range.1 ((perm_perm c).mem_iff.1 (p.mem_iff.1 ha))
    have hb := List.mem_range.1 ((perm_perm c).mem_iff.1 hb)
    have e := Nat.le_antisymm h1 h2
    simp only [List.getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at e
    exact (d.getElem_inj_iff).1 e
  · rw [List.pairwise_map]
    refine (perm_sorted _).imp_of_mem fun {a b} ha hb e => ?_
    have ha := List.mem_range.1 ((perm_perm _).mem_iff.1 ha)
    have hb := List.mem_range.1 ((perm_perm _).mem_iff.1 hb)
    rwa [relabel_get (by simpa using ha), relabel_get (by simpa using hb)] at e
theorem idx_map (σ : Equiv.Perm Nat) (i) (l : List Nat) : (l.map σ).idxOf (σ i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases e : a = i <;> simp [List.idxOf_cons, e, ih]

abbrev Sh := List (Nat × (Bool → Nat))
def act (σ : Nat → Equiv.Perm Nat) (π : List (List Nat)) : List (List Nat) := π.mapIdx fun p c => relabel (σ p) c
def Fits (N : Nat) (sh : Sh) (π : List (List Nat)) : Prop :=
  π.map List.length = sh.map (·.1) ∧ ∀ c ∈ π, c.Nodup ∧ ∀ x ∈ c, x < N
def Adm (sh o : Sh) (σ : Nat → Equiv.Perm Nat) : Prop :=
  (∀ p x, sh[p]? = some x → Keeps (σ p) x.1 ∧ (x.2 false = x.2 true → Keeps (σ p) (x.2 true))) ∧
  (∀ p, sh.length ≤ p → σ p = .refl _) ∧ ∀ y ∈ o, σ y.1 (y.2 true) = y.2 false
theorem Fits.get {sh π} {p : Nat} {x} (h : Fits N sh π) (hx : sh[p]? = some x) : ∃ c, π[p]? = some c ∧ c.length = x.1 := by
  have := congrArg (·[p]?) h.1; simpa [hx] using this
theorem Fits.get' {sh π} {p : Nat} {c} (h : Fits N sh π) (hx : π[p]? = some c) : ∃ x, sh[p]? = some x ∧ x.1 = c.length := by
  have := congrArg (·[p]?) h.1.symm
  simp only [List.getElem?_map, hx, Option.map_some, Option.map_eq_some_iff] at this; exact this
theorem Fits.act {sh π} {σ : Nat → Equiv.Perm Nat} (h : Fits N sh π) (k : ∀ p x, sh[p]? = some x → Keeps (σ p) x.1) :
    Fits N sh (act σ π) ∧ act (fun p => (σ p).symm) (act σ π) = π := by
  have k' : ∀ p c, π[p]? = some c → Keeps (σ p) c.length := fun p c e => by
    obtain ⟨x, a, b⟩ := h.get' e; exact b ▸ k p x a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← h.1]; apply List.ext_getElem? ; intro p; simp [Hide.act, Function.comp_def]
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_mapIdx.1 hc
    have q := relabel_perm (k' p _ (List.getElem?_eq_getElem hp))
    have := h.2 _ (List.getElem_mem hp)
    exact ⟨q.nodup_iff.2 this.1, fun x hx => this.2 x (q.mem_iff.1 hx)⟩
  · apply List.ext_getElem (by simp [Hide.act]); intro p h1 h2
    simp [Hide.act, relabel_inv (k' p _ (List.getElem?_eq_getElem h2))]
theorem perm_act {sh o π σ p x} (h : Fits N sh π) (a : Adm sh o σ) (hx : sh[p]? = some x) :
    (perm ((act σ π).getD p [])).map (σ p) = perm (π.getD p []) := by
  obtain ⟨c, e, l⟩ := h.get hx
  simp only [List.getD, act, List.getElem?_mapIdx, e, Option.map_some, Option.getD_some]
  exact perm_relabel (l ▸ (a.1 p x hx).1) (h.2 c (List.mem_of_getElem? e)).1
theorem split_sum {α β : Type} [DecidableEq β] (X : Finset α) (a : Bool → α → β) (w : Bool → α → ℚ) (g : Bool → β → α → ℚ)
    (h : ∀ v, ∑ π ∈ X, (if a false π = v then w false π else 0) * g false v π =
      ∑ π ∈ X, (if a true π = v then w true π else 0) * g true v π) :
    ∑ π ∈ X, w false π * g false (a false π) π = ∑ π ∈ X, w true π * g true (a true π) π := by
  have : ∀ s, ∑ π ∈ X, w s π * g s (a s π) π = ∑ v ∈ X.image (a false) ∪ X.image (a true),
      ∑ π ∈ X, (if a s π = v then w s π else 0) * g s v π := by
    intro s; rw [sum_comm]; apply sum_congr rfl; intro π m
    have : a s π ∈ X.image (a false) ∪ X.image (a true) := by
      cases s; exacts [mem_union_left _ (mem_image_of_mem _ m), mem_union_right _ (mem_image_of_mem _ m)]
    simp only [ite_mul, zero_mul, sum_ite_eq, if_pos this]
  rw [this, this]; exact sum_congr rfl fun v _ => h v
theorem keeps_swap {a b n} (h : a < n ↔ b < n) : Keeps (Equiv.swap a b) n := fun i => by
  rw [Equiv.swap_apply_def]; split_ifs <;> simp_all

theorem ev_eq (b : Bool) (t : Tr) : ∀ (sh o : Sh) (X : Finset (List (List Nat))) (w : Bool → _ → ℚ),
    t.WF sh o → (∀ π, π ∈ X ↔ Fits N sh π) → (∃ σ, Adm sh o σ) →
    (∀ σ, Adm sh o σ → ∀ π ∈ X, w false π = w true (act σ π)) →
    ∑ π ∈ X, w false π * t.ev N false b π = ∑ π ∈ X, w true π * t.ev N true b π := by
  induction t with
  | ret a =>
    rintro sh o X w - hX ⟨σ, s⟩ hw
    have k := fun p x e => (s.1 p x e).1
    have k' : ∀ p x, sh[p]? = some x → Keeps (σ p).symm x.1 := fun p x e => (k p x e).symm
    refine sum_nbij' (act σ) (act fun p => (σ p).symm) (fun π m => (hX _).2 (((hX _).1 m).act k).1)
      (fun π m => (hX _).2 (((hX _).1 m).act k').1) (fun π m => (((hX _).1 m).act k).2)
      (fun π m => (((hX _).1 m).act k').2) fun π m => ?_
    rw [hw σ s π m]; rfl
  | coin k ih =>
    intro sh o X w h hX s hw
    simp only [Tr.ev, avg, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm, sum_comm (s := X)]
    congr 1; exact sum_congr rfl fun v _ => ih v sh o X w (h v) hX s hw
  | plan n m k ih =>
    rintro sh o X w h hX ⟨σ, s⟩ hw
    let X' := (X ×ˢ (Vec N n).filter List.Nodup).image fun x => x.1 ++ [x.2]
    have e : ∀ s, ∑ π ∈ X, w s π * (Tr.plan n m k).ev N s b π =
        (∑ π ∈ X', w s π.dropLast * k.ev N s b π) / (N : ℚ) ^ n := by
      intro s
      rw [sum_image (by rintro ⟨⟩ _ ⟨⟩ _ e; simpa using List.append_inj' e rfl), sum_product, sum_div]
      apply sum_congr rfl; intro π _
      simp only [Tr.ev, draws_eq _ n [] .nil, List.nil_append, List.dropLast_concat, ← mul_sum,
        sum_filter, mul_div_assoc]
    rw [e, e]; congr 1
    refine ih _ o X' (fun s π => w s π.dropLast) h (fun π => ?_) ⟨σ, fun p x e => ?_, fun p l => s.2.1 p (by simp at l; omega), s.2.2⟩ ?_
    · simp only [X', mem_image, mem_product, mem_filter, hX, mem_Vec, Fits, List.map_append]
      constructor
      · rintro ⟨⟨π, c⟩, ⟨⟨a, b⟩, ⟨l, d⟩, e⟩, rfl⟩
        refine ⟨by simp_all, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact b x hx
        · rw [List.mem_singleton.1 hx]; exact ⟨e, d⟩
      · rintro ⟨a, b⟩
        rcases List.eq_nil_or_concat π with rfl | ⟨π, c, rfl⟩
        · simp at a
        · rw [List.concat_eq_append] at *
          rw [List.map_append] at a
          have := List.append_inj' a rfl
          exact ⟨(π, c), ⟨⟨this.1, fun x hx => b x (by simp [hx])⟩, ⟨by simpa using this.2, (b c (by simp)).2⟩,
            (b c (by simp)).1⟩, rfl⟩
    · by_cases l : p < sh.length
      · rw [List.getElem?_append_left l] at e; exact s.1 p x e
      · rw [s.2.1 p (by omega)]; exact ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    · intro τ a π' m'
      obtain ⟨⟨π, c⟩, m2, rfl⟩ := mem_image.1 m'
      replace m' : π ∈ X := (mem_product.1 m2).1
      have len : π.length = sh.length := by simpa using congrArg List.length ((hX π).1 m').1
      have := hw (fun p => if p < sh.length then τ p else σ p) ⟨fun p x e => ?_, fun p l => ?_, fun y hy => ?_⟩ π m'
      · simp only [List.dropLast_concat, this, act, List.mapIdx_concat]
        congr 1; apply List.ext_getElem (by simp); intro p h1 h2
        simp at h1; simp [← len, h1]
      · have l := (List.getElem?_eq_some_iff.1 e).1
        simp only [if_pos l]; exact a.1 p x (by rw [List.getElem?_append_left l]; exact e)
      · simp only [if_neg (Nat.not_lt.2 l)]; exact s.2.1 p l
      · simp only; split; exacts [a.2.2 y hy, s.2.2 y hy]
  | place p i k ih =>
    rintro sh o X w ⟨⟨x, hx, r⟩, c, h⟩ hX ⟨σ, s⟩ hw
    refine split_sum X (fun s π => (perm (π.getD p [])).idxOf (i s)) w (fun s v π => (k v).ev N s b π) fun v => ?_
    refine ih v sh _ X (fun s π => if (perm (π.getD p [])).idxOf (i s) = v then w s π else 0) (h v) hX ?_ ?_
    · refine ⟨Function.update σ p ((σ p).trans (Equiv.swap (σ p (i true)) (i false))), fun p' x' e => ?_,
        fun p' l => ?_, fun y hy => ?_⟩
      · by_cases q : p' = p
        · subst q; rw [hx] at e; cases e
          obtain ⟨k1, k2⟩ := s.1 _ _ hx
          have r0 := r false; have r1 := r true
          simp only [Function.update_self]
          refine ⟨fun j => ?_, fun e j => ?_⟩
          · exact (keeps_swap (by rw [k1]; omega) _).trans (k1 j)
          · exact (keeps_swap (by rw [k2 e]; omega) _).trans (k2 e j)
        · rw [Function.update_of_ne q]; exact s.1 _ _ e
      · have := (List.getElem?_eq_some_iff.1 hx).1
        rw [Function.update_of_ne (by omega)]; exact s.2.1 _ l
      · rcases List.mem_cons.1 hy with rfl | hy
        · simp
        · have e := s.2.2 y hy
          by_cases q : y.1 = p
          · have c := c y hy q
            rw [q] at e ⊢; simp only [Function.update_self, Equiv.trans_apply]
            by_cases z : y.2 true = i true
            · rw [z, c.2 z]; simp
            · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using z) (by rw [e]; exact fun u => z (c.1 u)), e]
          · rw [Function.update_of_ne q]; exact e
    · intro τ a π m
      have a' : Adm sh o τ := ⟨a.1, a.2.1, fun y hy => a.2.2 y (by simp [hy])⟩
      have e : τ p (i true) = i false := a.2.2 (p, i) (by simp)
      simp only [hw τ a' π m]
      rw [← perm_act ((hX π).1 m) a hx, ← e, idx_map]
  | kinds p m k ih =>
    rintro sh o X w ⟨⟨x, hx, r⟩, h⟩ hX s hw
    refine split_sum X (fun s π => (perm (π.getD p [])).map fun j => decide (j < m)) w
      (fun s v π => (k v).ev N s b π) fun v => ?_
    refine ih v sh _ X (fun s π => if ((perm (π.getD p [])).map fun j => decide (j < m)) = v then w s π else 0)
      (h v) hX s fun τ a π hm => ?_
    have k := (a.1 p x hx).2 (by rw [r, r]); rw [r] at k
    simp only [hw τ a π hm]
    rw [← perm_act ((hX π).1 hm) a hx, List.map_map]
    simp only [Function.comp_def, k _]
theorem Tr.sides_eq (b) (t : Tr) (h : t.WF [] []) : t.ev N false b [] = t.ev N true b [] := by
  simpa using ev_eq (N := N) b t [] [] {[]} (fun _ _ => 1) h (fun π => by simp [Fits]; rintro rfl; simp)
    ⟨fun _ => .refl _, by simp [Adm]⟩ (by simp)
theorem Tr.sides (hN : 0 < N) (t : Tr) (h : t.WF [] []) : t.ev N false true [] + t.ev N true false [] ≤ 1 := by
  rw [t.sides_eq true h]; exact t.ev_two hN true []
end Hide
