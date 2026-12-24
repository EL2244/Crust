import MultiplierTestProtocol
import FractionFits
/-! Soundness of the second form (elements at points of L, residue tail), with either test, and completeness. -/
open Finset Polynomial
namespace AesProofSig

/-- Public data. Data rows Rw, rows S_i indexed by Ks, places z b with weights ka b, public elements Y. Pi is the
pad part only; the S-term is added by the tail. cut solves for the multipliers of the tail. -/
structure PubR (S L P ι X Y Rw Ks α : Type) [Field S] [Field L] [Algebra S L] [Fintype Ks] (a m q : ℕ) where
  x : P → S
  hp : ι → L
  φ : L ≃+* L
  n1 : ℕ
  n2 : ℕ
  d : ℕ
  e : ℕ
  z : α → L
  ka : α → L
  xs : Ks → S[X]
  cut : (Rw × α → L) → Ks → Rw → S[X]
  cut_deg : ∀ w i s, (cut w i s).natDegree ≤ e
  cut_val : ∀ w s b, ka b * aeval (z b) (∑ i, xs i * cut w i s) = w (s, b)
  pubv : Y → L
  A : Cube a → Cube m → ι → Form L (Rw × α ⊕ Y)
  B : Cube a → Cube m → ι → Form L (Rw × α ⊕ Y)
  C : Cube a → Cube m → ι → Form L (Rw × α ⊕ Y)
  Lin : X → Form L (Rw × α ⊕ Y)
  ζq : Fin q → Form L (Rw × α ⊕ Y)
  ζ : Fin m → Form L (Rw × α ⊕ Y) × Form L (Rw × α ⊕ Y)
  pa : Cube a → Form L (Rw × α ⊕ Y)
  Pi : Form L (Rw × α ⊕ Y)

variable {S L P ι X Y Rw Ks α Cj Vn : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Rw] [Fintype Ks] [Fintype α] [Fintype Cj]
  {a m q : ℕ} (pb : PubR S L P ι X Y Rw Ks α a m q)
lemma desc_shift {U : Type} [Fintype U] (k : (U → ℕ → L) → L → Proto) (T : L) : ∀ n ψ c y,
    desc k n ψ c (y + T) = desc (fun c y => k c (y + T)) n ψ c y
  | 0, _, _, _ => rfl
  | n + 1, ψ, c, y => by
    simp only [desc, ← desc_shift k T n]; congr 1; funext o δ; congr 1; ring

namespace PubR
def ev (t : Rw × α → L) := evF (Sum.elim t pb.pubv) pb.φ (pb.n2 + 1 + pb.n1)
def ew (t : Rw × α → L) := evF (Sum.elim t pb.pubv) ((pb.φ ^ 2 ^ pb.n1) ^ 2) pb.n2
def Rel (t : Rw × α → L) : Prop :=
  (∀ i b h, pb.ew t (pb.A i b h) * pb.ev t (pb.B i b h) = pb.ev t (pb.C i b h)) ∧ ∀ x, pb.ew t (pb.Lin x) = 0
def back (fn : (Rw × α ⊕ Y → L) → L → Proto) (F : Form L (Rw × α ⊕ Y)) (y : L) (G : Cube a → Form L (Rw × α ⊕ Y))
    (ε : Cube a → L) : Proto :=
  desc (joint (desc (fun c y => fn (c · 0) y) pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2)) (pb.φ ^ 2 ^ pb.n1)
    (Sum.elim (fun t => (G t).1) fun x => (pb.Lin x).1) (Sum.elim (fun t => ε t - (G t).2) fun x => - (pb.Lin x).2))
    pb.n1 pb.φ F.1 (y - F.2)
noncomputable def mid (fn : (Rw × α ⊕ Y → L) → L → Proto) (τ : (Fin m → L) × (Fin a → L)) : Proto :=
  qt pb.hp pb.A pb.B pb.C pb.ζq fun A B C s pw => zc (os (eqv τ.2) pb.pa pb.Pi (pb.back fn)) m τ.1 A B C pb.ζ s pw
def backErrs (eJ : ℚ) : List ℚ := List.replicate pb.n1 ((1:ℚ) / Fintype.card L) ++ ((1:ℚ) / Fintype.card L ::
  (List.replicate pb.n2 ((1:ℚ) / Fintype.card L) ++ [eJ]))
def midErrs (eJ : ℚ) : List ℚ := ((2 * q : ℕ):ℚ) / Fintype.card L :: (List.replicate m ((2:ℚ) / Fintype.card L) ++
  ((1:ℚ) / Fintype.card L :: 0 :: pb.backErrs eJ))
variable {eJ : ℚ} {fn : (Rw × α ⊕ Y → L) → L → Proto}
lemma os_shift (T : L) (e : Cube a → L) : os e pb.pa pb.Pi (pb.back fn) =
    os e pb.pa (pb.Pi + (0, T)) (pb.back fun c y => fn c (y + T)) := by
  funext A B C s pw
  simp only [os, back, joint, ← add_assoc, Prod.fst_add, Prod.snd_add, add_zero]
  congr 1; funext c' χ; congr 1; funext ε _
  rw [show ∀ u v : L, u - v = u - (v + T) + T from fun u v => by ring, desc_shift]
  congr 1; funext c y; unfold joint; congr 1; funext o δ
  rw [← desc_shift (fun c y => fn (c · 0) y)]; congr 1; ring
lemma mid_keep (h : ∀ c y, Doomed (fn c y) [eJ]) (τ) : Doomed (pb.mid fn τ) (pb.midErrs eJ) :=
  Doomed.keep (by positivity) fun _ _ => zc_keep _ _ _ (by positivity) (fun _ _ _ _ _ =>
    Doomed.keep (by positivity) fun _ _ => Doomed.keep le_rfl fun _ _ =>
      desc_sound 0 False _ _ 0 _ _ _ _ (fun _ _ _ => Doomed.keep (by positivity) fun _ _ =>
        desc_sound 0 False _ _ 0 _ _ _ _ (fun _ _ _ => h _ _) (by simp)) (by simp)) _ _ _ _ _ _ _ _
theorem mid_sound (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (t) (T : L) (rel : ¬ pb.Rel t)
    (hf : ∀ c y, ∑ u, c u * Sum.elim t pb.pubv u + T ≠ y → Doomed (fn c y) [eJ]) :
    pr (fun τ => ¬ Doomed (pb.mid fn τ) (pb.midErrs eJ)) ≤ ((a + m : ℕ):ℚ) / Fintype.card L := by
  have back : ∀ f y G ε, ¬ ((pb.ev t f = y ∧ ∀ i, pb.ew t (G i) = ε i) ∧ ∀ x, pb.ew t (pb.Lin x) = 0) →
      Doomed (pb.back (fun c y => fn c (y + T)) f y G ε) (pb.backErrs eJ) := by
    intro f y G ε h
    refine desc_sound (Sum.elim t pb.pubv) _ _ _ (pb.n2 + 1) _ _ _ _ (joint_sound _ _ _ pb.n2 _ _ _ fun c y h => ?_) ?_
    · refine desc_sound (Sum.elim t pb.pubv) True _ _ 0 _ _ _ _ (fun c y h => hf _ _ fun z => h ⟨?_, trivial⟩) (by simpa using h)
      simpa only [lin, pow_zero, range_one, sum_singleton, RingAut.one_apply] using add_right_cancel z
    · rintro ⟨h1, h2⟩
      exact h ⟨⟨eq_sub_iff_add_eq.1 h1, fun t => eq_sub_iff_add_eq.1 (h2 (.inl t))⟩,
        fun x => eq_neg_iff_add_eq_zero.1 (h2 (.inr x))⟩
  simp only [mid, pb.os_shift T]
  by_cases hl : ∀ x, pb.ew t (pb.Lin x) = 0
  swap
  · rw [pr_false fun τ h => h (Doomed.keep (by positivity) fun _ _ => zc_keep _ _ _ (by positivity) (fun _ _ _ _ _ =>
      Doomed.keep (by positivity) fun _ _ => Doomed.keep le_rfl fun _ _ => back _ _ _ _ fun z => hl z.2) _ _ _ _ _ _ _ _)]
    positivity
  obtain ⟨i, b, h, hb⟩ : ∃ i b h, pb.ew t (pb.A i b h) * pb.ev t (pb.B i b h) ≠ pb.ev t (pb.C i b h) := by
    by_contra z; push Not at z; exact rel ⟨z, hl⟩
  refine (pr_mono fun τ hτ => ?_).trans (pr_tau a m
    (fun i b => pb.ew t (pb.A i b h) * pb.ev t (pb.B i b h) - pb.ev t (pb.C i b h))
    fun z => hb (sub_eq_zero.1 (congrFun (congrFun z i) b)))
  by_contra z
  refine hτ (qt_sound (pb.ev t) (pb.ew t) pb.hp hh hq (eqv τ.2) τ.1 _ _ _ _ _ _ h z fun A B C s pw h1 => ?_)
  exact zc_sound (pb.ev t) (pb.ew t) (eqv τ.2) _ _ (os_sound (pb.ev t) (pb.ew t) _ _ _ _ _ fun f y G ε h2 =>
    back f y G ε fun z => h2 z.1) m _ _ _ _ _ _ _ h1
theorem mid_complete (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (t) (T : L) (rel : pb.Rel t)
    (hf : ∀ c y, ∑ u, c u * Sum.elim t pb.pubv u + T = y → Complete (fn c y)) (τ) : Complete (pb.mid fn τ) := by
  simp only [mid, pb.os_shift T]
  refine qt_complete (pb.ev t) (pb.ew t) pb.hp hh hq (eqv τ.2) τ.1 _ _ _ _ _ (fun h => by simp [val, rel.1])
    fun A B C s pw h1 => zc_complete (pb.ev t) (pb.ew t) (eqv τ.2) _
      (os_complete (pb.ev t) (pb.ew t) _ _ _ _ fun f y G ε h2 => ?_) m _ _ _ _ _ _ _ h1
  refine desc_complete (Sum.elim t pb.pubv) _ (pb.n2 + 1) _ _ _ _ (fun c y h => joint_complete (Sum.elim t pb.pubv) _ pb.n2 _ _ _
    (fun c y h => ?_) c y h ?_) (eq_sub_iff_add_eq.2 h2.1)
  · refine desc_complete (Sum.elim t pb.pubv) _ 0 _ _ _ _ (fun c y h => hf _ _ (congrArg (· + T) ?_)) (by simpa using h)
    simpa only [lin, pow_zero, range_one, sum_singleton, RingAut.one_apply] using h
  · rintro (i | x)
    · exact eq_sub_iff_add_eq.2 (h2.2 i)
    · exact eq_neg_iff_add_eq_zero.2 (rel.2 x)

variable (J : Cj → Finset P) (good : Cj → Prop) (pl : Vn → P) (col : Vn → Rw ⊕ Ks → S)
def chk (c : Rw × α ⊕ Y → L) (W : Ks → S[X]) (u : Vn) : Prop := ∀ i, (W i).eval (pb.x (pl u)) =
  col u (.inr i) + ∑ s, (pb.cut (fun r => c (.inl r)) i s).eval (pb.x (pl u)) * col u (.inl s)
/-- The tail: degrees, the check, and a passing version at each queried place. -/
def tail (Us : Finset Vn) (E : Prop) (c : Rw × α ⊕ Y → L) (y : L) : Proto :=
  .round (Ks → S[X]) Cj fun W j => .done (((∀ i, (W i).natDegree ≤ pb.d + pb.e) ∧
    TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * W i) = y - ∑ r, c (.inr r) * pb.pubv r) ∧ good j ∧
    (∀ p ∈ J j, ∃ u ∈ Us, pl u = p ∧ pb.chk pl col c W u) ∧ E)
noncomputable def el (D : S[X]) (G : Rw ⊕ Ks → S[X]) (u : Rw × α) : L := aeval (pb.z u.2) (G (.inl u.1)) / aeval (pb.z u.2) D
noncomputable def sT (D : S[X]) (G : Rw ⊕ Ks → S[X]) : L :=
  ∑ b, pb.ka b * ∑ i, aeval (pb.z b) (pb.xs i) * (aeval (pb.z b) (G (.inr i)) / aeval (pb.z b) D)
variable {J good}
lemma tail_sound {r n} (hn : pb.d + pb.e + r ≤ n) (hJ : ∀ A : Finset P, A.card ≤ n → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ)
    (hx : Function.Injective pb.x) (hz : ∀ b, r < (minpoly S (pb.z b)).natDegree) (Us : Finset Vn) (E D0 G0) (h0 : D0 ≠ 0) (h1 : D0.natDegree ≤ r)
    (sub : ∀ T ⊆ Us, Set.InjOn (fun u => pb.x (pl u)) T → ∃ A D G, T ⊆ A ∧
      TailVanishing.Fits (fun u => pb.x (pl u)) col pb.d r A D G ∧ ∀ i, D0 * G i = D * G0 i)
    (c y) (h : ∑ u, c u * Sum.elim (pb.el D0 G0) pb.pubv u + pb.sT D0 G0 ≠ y) : Doomed (pb.tail J good pl col Us E c y) [eJ] := by
  classical
  refine Doomed.round (fun W j => ((∀ i, (W i).natDegree ≤ pb.d + pb.e) ∧
    TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * W i) = y - ∑ r, c (.inr r) * pb.pubv r) ∧ good j ∧
    J j ⊆ (Us.filter (pb.chk pl col c W)).image pl) (fun W => ?_) fun W j hc w => hc ⟨w.1, w.2.1, fun p hp => ?_⟩
  · by_cases big : ((Us.filter (pb.chk pl col c W)).image pl).card ≤ n
    · exact (pr_mono fun _ h => h.2).trans (hJ _ big)
    refine (pr_false fun j w => ?_).le.trans ((pr_nonneg _).trans (hJ ∅ (by simp)))
    obtain ⟨T, _, t1, t2, t3⟩ := MultiplierTest.extend pl (Us.filter (pb.chk pl col c W)) ∅
      (image_nonempty.1 (card_pos.1 (lt_of_le_of_lt (Nat.zero_le n) (not_le.1 big)))) (empty_subset _) (by simp)
    have t4 : n < T.card := by rw [t3]; convert not_le.1 big
    have t5 : Set.InjOn (fun u => pb.x (pl u)) T := fun _ a _ b e => t2 a b (hx e)
    obtain ⟨A, D, G, b0, bf, hs⟩ := sub T (t1.trans (filter_subset _ _)) t5
    have := TailVanishing.j_count _ col pb.d r pb.e A T D D0 G G0 bf h0 h1 hs b0 t5 _ (pb.cut_deg fun r => c (.inl r)) W w.1.1
      (fun i u hu => (mem_filter.1 (t1 hu)).2 i) pb.z pb.ka hz pb.xs _ w.1.2 fun e => h (by
        simp only [pb.cut_val] at e
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, el, sT]
        linear_combination -e)
    omega
  · obtain ⟨u, a, rfl, b⟩ := w.2.2.1 p hp
    exact mem_image.2 ⟨u, mem_filter.2 ⟨a, b⟩, rfl⟩
lemma tail_complete (F : Rw ⊕ Ks → S[X]) (hF : ∀ w, (F w).natDegree ≤ pb.d) (Us) (hU : ∀ p, p ∈ Us) (c y)
    (h : ∑ u, c u * Sum.elim (pb.el 1 F) pb.pubv u + pb.sT 1 F = y) :
    Complete (pb.tail J (fun _ => True) id (fun p w => (F w).eval (pb.x p)) Us True c y) := by
  refine ⟨fun i => F (.inr i) + ∑ s, pb.cut (fun r => c (.inl r)) i s * F (.inl s), fun j => ⟨⟨fun i => ?_, ?_⟩, trivial,
    fun p _ => ⟨p, hU p, rfl, fun i => by simp [eval_finsetSum]⟩, trivial⟩⟩
  · exact (natDegree_add_le _ _).trans (max_le ((hF _).trans (by omega)) (natDegree_sum_le_of_forall_le _ _ fun s _ =>
      natDegree_mul_le.trans ((add_le_add (pb.cut_deg _ _ _) (hF _)).trans (by omega))))
  · rw [TailVanishing.recombine pb.z pb.ka pb.xs _ (pb.cut fun r => c (.inl r)) (fun s b => aeval (pb.z b) (F (.inl s)))
      (fun i b => aeval (pb.z b) (F (.inr i))) fun b i => by simp [map_sum]]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, el, sT, map_one, div_one] at h
    simp only [pb.cut_val]; linear_combination h

section Output
variable (J good) {n η : ℕ} (σ : Rw ⊕ Ks ≃ Fin n)
noncomputable def protoP (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S)
    (E : (Fin (η + n - 1) → S) → (Fin η → S[X]) → Prop) : Proto :=
  .round Unit (Fin (η + n - 1) → S) fun _ g =>
  .round {R : Fin η → S[X] // ∀ i, (R i).natDegree ≤ pb.d} ((Fin m → L) × (Fin a → L)) fun R τ =>
  pb.mid (pb.tail J good id (fun p w => col p (σ w)) (pass pb.x D col mask g R.1) (E g R.1)) τ
/-- Soundness of the second form with the unique-fit test: d* = d + e; elements are the values at z of the interpolated rows. -/
theorem rbrP (hJ : ∀ A : Finset P, A.card ≤ pb.d + pb.e → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ)
    (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (D col mask E)
    (hE : ∀ g R, E g R → ¬ pb.Rel (pb.el 1 fun w => extr pb.x D col mask g R (σ w))) :
    Doomed (pb.protoP (η := η) J good σ D col mask E) ((Fintype.card P).choose (pb.d + 2) / (Fintype.card S : ℚ) ^ η ::
      ((a + m : ℕ):ℚ) / Fintype.card L :: pb.midErrs eJ) := by
  refine Doomed.round (fun _ g => _) (fun _ => test_count pb.x D col mask hx pb.d) fun _ g hg R => ?_
  by_cases e : E g R.1
  swap
  · refine (pr_false fun τ h => h (pb.mid_keep (fun _ _ => ?_) τ)).le.trans (by positivity)
    exact Doomed.keep ((pr_nonneg _).trans (hJ ∅ (by simp))) fun _ _ w => e w.2.2.2
  refine pb.mid_sound hh hq _ _ (hE _ _ e) (pb.tail_sound id _ (r := 0) le_rfl hJ hx
    (fun b => minpoly.natDegree_pos (IsIntegral.of_finite S _)) _ _ 1 _ one_ne_zero (by simp) fun T hT _ =>
      ⟨_, 1, _, hT, ⟨one_ne_zero, by simp, fun w => by_contra fun z => hg ⟨R.1, R.2, _, z⟩, fun p hp w => ?_⟩, fun _ => rfl⟩)
  rw [eval_one, one_mul]; exact (extr_eval _ _ _ _ hx _ _ _ hp).symm
theorem completeP (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (F : Fin n → S[X]) (M : Fin η → S[X])
    (hF : ∀ w, (F w).natDegree ≤ pb.d) (hM : ∀ i, (M i).natDegree ≤ pb.d) (rel : pb.Rel (pb.el 1 fun w => F (σ w))) :
    Complete (pb.protoP J (fun _ => True) σ univ (fun p w => (F w).eval (pb.x p)) (fun p i => (M i).eval (pb.x p)) fun _ _ => True) :=
  ⟨(), fun g => ⟨⟨fun i => M i + ∑ j : Fin n, Polynomial.C (g ⟨i + j, by omega⟩) * F j, fun i =>
    (natDegree_add_le _ _).trans (max_le (hM i) (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hF j)))⟩,
    pb.mid_complete hh hq _ _ rel (pb.tail_complete _ (fun _ => hF _) _ fun p => by simp [pass, hank, eval_finsetSum])⟩⟩
end Output

section mult
open MultiplierTest
variable (J good) (r : ℕ) (Bm : Fin (r + 1) → S[X]) (ex : (Rw ⊕ Ks) × Fin (r + 1) → ℕ) (Dom : Finset Vn) (cb : Vn → L)
open Classical in
noncomputable def passM (f : Fin (r + 1) → L × L) (R : L[X]) : Finset Vn := Dom.filter (Passes (fun u => pb.x (pl u)) col cb r Bm ex f R)
noncomputable def protoM (E : (Fin (r + 1) → L × L) → L[X] → Prop) : Proto :=
  .round Unit (Fin (r + 1) → L × L) fun _ f =>
  .round {R : L[X] // R.natDegree ≤ pb.d + r} ((Fin m → L) × (Fin a → L)) fun R τ =>
  pb.mid (pb.tail J good pl col (pb.passM pl col r Bm ex Dom cb f R.1) (E f R.1)) τ
/-- There are s versions at distinct places, every such choice fits fractions, and for every fit the values at z have property Q. -/
def Ext (Q : (Rw × α → L) → Prop) (U : Finset Vn) : Prop :=
  (∃ T ⊆ U, Set.InjOn pl T ∧ T.card = pb.d + 2 + 2 * r) ∧
  ∀ T ⊆ U, Set.InjOn pl T → T.card = pb.d + 2 + 2 * r → Flat (fun u => pb.x (pl u)) col pb.d r T ∧
    ∀ D G, Fits (fun u => pb.x (pl u)) col pb.d r T D G → Q (pb.el D G)
/-- If extraction succeeds, some values have property Q. -/
theorem Ext.out {Q U} (h : pb.Ext pl col r Q U) : ∃ t, Q t :=
  let ⟨T, a, b, c⟩ := h.1; let ⟨⟨D, G, f⟩, e⟩ := h.2 T a b c; ⟨_, e D G f⟩
/-- Soundness of the second form with the list test, lists of at most v versions a place, exponents below n': d* = max(d + 1 + 2r, d + e + r). -/
theorem rbrM (v n' : ℕ) (hJ : ∀ A : Finset P, A.card ≤ max (pb.d + 1 + 2 * r) (pb.d + pb.e + r) → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ)
    (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (hz : ∀ b, r < (minpoly S (pb.z b)).natDegree) (hm : ∀ j, (Bm j).Monic) (hd : ∀ j, (Bm j).natDegree = j)
    (he : Function.Injective ex) (hn : ∀ k, ex k < n') (hv : ∀ p, (Dom.filter (pl · = p)).card ≤ v)
    (E) (hE : ∀ f R, E f R → ¬ pb.Ext pl col r pb.Rel (pb.passM pl col r Bm ex Dom cb f R)) :
    Doomed (pb.protoM J good pl col r Bm ex Dom cb E)
      ((v : ℚ) ^ (pb.d + 2 + 2 * r) * (Fintype.card P).choose (pb.d + 2 + 2 * r) * ((n' : ℚ) / Fintype.card L) ^ (r + 1) ::
        ((a + m : ℕ):ℚ) / Fintype.card L :: pb.midErrs eJ) := by
  classical
  set ξ := fun u => pb.x (pl u)
  set d := pb.d
  have ij : ∀ T : Finset Vn, Set.InjOn ξ T ↔ Set.InjOn pl T := fun T =>
    ⟨fun h _ a _ b e => h a b (congrArg pb.x e), fun h _ a _ b e => h a b (hx e)⟩
  have im : ∀ T : Finset Vn, (T.image ξ).card = (T.image pl).card := fun T => by
    rw [← card_image_of_injective _ hx, image_image]; rfl
  have M := (multiplier_extract_list (L := L) ξ col cb d r n' Bm (monic_basis r Bm hm hd) ex he hn Dom).trans (Nat.mul_le_mul_right _
    (transversal_count ξ Dom v _ (Fintype.card P) (fun y => by
      by_cases h : ∃ p, pb.x p = y
      · obtain ⟨p, rfl⟩ := h
        refine le_trans (card_le_card fun u hu => ?_) (hv p)
        simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hx hu.2⟩
      · rw [filter_eq_empty_iff.2 fun u _ e => h ⟨_, e⟩]; simp) (by convert (im Dom).le.trans (card_le_univ _))))
  refine Doomed.round (fun _ f => ∃ R : L[X], R.natDegree ≤ d + r ∧ ∃ A ⊆ Dom, Set.InjOn ξ A ∧ d + 2 + 2 * r ≤ A.card ∧
    (∀ p ∈ A, Passes ξ col cb r Bm ex f R p) ∧ ¬ Flat ξ col d r A)
    (fun _ => (pr_le_of_card fun T hT => (card_le_card fun f hf => by
      simp only [mem_filter, mem_univ, true_and]; exact hT f hf).trans M).trans (le_of_eq ?_)) fun _ f hf R => ?_
  · have : (Fintype.card L : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    push_cast; rw [div_pow, mul_pow _ (Fintype.card L : ℚ), mul_pow (Fintype.card L : ℚ)]; field_simp
  set U := pb.passM pl col r Bm ex Dom cb f R.1 with hUd
  have hU : ∀ A ⊆ U, Set.InjOn ξ A → d + 2 + 2 * r ≤ A.card → Flat ξ col d r A := fun A hA hi hc => by_contra fun h =>
    hf ⟨R.1, R.2, A, fun u hu => (mem_filter.1 (hA hu)).1, hi, hc, fun u hu => (mem_filter.1 (hA hu)).2, h⟩
  by_cases few : (U.image pl).card ≤ d + 1 + 2 * r
  · refine (pr_false fun τ h => h (pb.mid_keep (fun _ _ => ?_) τ)).le.trans (by positivity)
    refine Doomed.round (fun _ c => good c ∧ J c ⊆ U.image pl) (fun _ => hJ _ (few.trans (le_max_left _ _)))
      fun _ _ h w => h ⟨w.2.1, fun p hp => ?_⟩
    obtain ⟨u, a, b, _⟩ := w.2.2.1 p hp
    exact mem_image.2 ⟨u, a, b⟩
  by_cases ok : pb.Ext pl col r pb.Rel U
  · refine (pr_false fun τ h => h (pb.mid_keep (fun _ _ => ?_) τ)).le.trans (by positivity)
    exact Doomed.keep ((pr_nonneg _).trans (hJ ∅ (by simp))) fun _ _ w => hE _ _ w.2.2.2 ok
  have hne : U.Nonempty := image_nonempty.1 (card_pos.1 (show 0 < (U.image pl).card by omega))
  have sub : ∀ T ⊆ U, Set.InjOn ξ T → ∃ A T' D G, T ⊆ A ∧ Fits ξ col d r A D G ∧ T' ⊆ U ∧ Set.InjOn ξ (T' : Finset Vn) ∧
      T'.card = d + 2 + 2 * r ∧ Fits ξ col d r T' D G := by
    intro T hT hi
    obtain ⟨A, h1, h2, h3, h4⟩ := extend ξ U T hne hT hi
    have h5 : A.card = (U.image pl).card := by rw [h4]; convert im U
    obtain ⟨D, G, hf⟩ := hU A h2 h3 (by omega)
    obtain ⟨T', hS, hc⟩ := exists_subset_card_eq (s := A) (n := d + 2 + 2 * r) (by omega)
    exact ⟨A, T', D, G, h1, hf, hS.trans h2, h3.mono hS, hc, hf.1, hf.2.1, hf.2.2.1, fun p hp => hf.2.2.2 p (hS hp)⟩
  obtain ⟨T0, a1, a2, a3, D0, G0, a4, rel⟩ : ∃ T ⊆ U, Set.InjOn pl T ∧ T.card = d + 2 + 2 * r ∧
      ∃ D G, Fits ξ col d r T D G ∧ ¬ pb.Rel (pb.el D G) := by
    by_contra z
    obtain ⟨_, T', D, G, _, _, b1, b2, b3, b4⟩ := sub ∅ (empty_subset _) (by simp)
    exact ok ⟨⟨T', b1, (ij _).1 b2, b3⟩, fun T h1 h2 h3 => ⟨hU T h1 ((ij _).2 h2) h3.ge,
      fun D G h4 => by_contra fun h5 => z ⟨T, h1, h2, h3, D, G, h4, h5⟩⟩⟩
  refine pb.mid_sound hh hq _ _ rel (pb.tail_sound pl col (le_max_right _ _) hJ hx hz _ _ D0 G0 a4.1 a4.2.1 fun T hT hi => ?_)
  obtain ⟨A, T', D, G, b0, bf, b1, b2, b3, b4⟩ := sub T hT hi
  exact ⟨A, D, G, b0, bf, fun i => list_unique ξ col d r U (fun S hS h1 h2 => hU S hS h1 h2.ge) T0 a1
    ((ij _).2 a2) a3 D0 G0 a4 i _ T' rfl b1 b2 b3 D G b4⟩
theorem completeM (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (hd : ∀ j, (Bm j).natDegree ≤ r)
    (F : Rw ⊕ Ks → S[X]) (hF : ∀ w, (F w).natDegree ≤ pb.d) (Λ : L[X]) (hΛ : Λ.natDegree ≤ pb.d + r) (rel : pb.Rel (pb.el 1 F)) :
    Complete (pb.protoM J (fun _ => True) id (fun p w => (F w).eval (pb.x p)) r Bm ex univ
      (fun p => Λ.eval (algebraMap S L (pb.x p))) fun _ _ => True) := by
  refine ⟨(), fun f => ?_⟩
  obtain ⟨R, hR, hp⟩ := MultiplierTest.complete pb.x pb.d r Bm hd ex f F hF Λ hΛ
  exact ⟨⟨R, hR⟩, pb.mid_complete hh hq _ _ rel (pb.tail_complete F hF _ fun p => (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, hp p⟩)⟩
end mult
end PubR
end AesProofSig
#print axioms AesProofSig.PubR.rbrP
#print axioms AesProofSig.PubR.completeP
#print axioms AesProofSig.PubR.rbrM
#print axioms AesProofSig.PubR.completeM
