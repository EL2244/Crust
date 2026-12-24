import BlockCiphers.SumsOfProducts.NormalForm.ColumnsSharedAmongRows
import BlockCiphers.SumsOfProducts.NormalForm.DeepForeheadStatement
import BlockCiphers.SumsOfProducts.NormalForm.RowLemmaCircuits

/-! The row lemma is proved with explicit parameters and data computable in polynomial time
(`USharing.exists_rows`): each row sum is corrected by a linear combination of pieces common to all rows. The
splittings for every fiber, index `p` and label run in parallel. A piece is indexed by a fiber and a view. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm Finset

universe u

variable {α : Type u} {e : α → Unif.Tree} {At Col Cl S Q V W Ans : α → Type} {P : Type} [∀ a, Coded (At a)]
  [∀ a, Fintype (At a)] [∀ a, Coded (Col a)] [∀ a, Fintype (Col a)] [∀ a, Coded (Cl a)] [∀ a, Fintype (Cl a)]
  [∀ a, Coded (S a)] [∀ a, Fintype (S a)] [∀ a, Coded (Q a)] [∀ a, Fintype (Q a)] [∀ a, Coded (V a)]
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] [Coded P] [Fintype P]
  {j A L₀ Δ D A' D' t₀ : ℕ} {t m : α → ℕ} {Win : ∀ a, Col a → Submodule F2 ((At a → F2) → F2)}
  {cl : ∀ a, Col a → (P → S a) → Cl a} {Lst : ∀ a, (P → S a) → Submodule F2 ((At a → F2) → F2)}
  {Fib : ∀ a, Col a × Cl a → Submodule F2 ((At a → F2) → F2)} {H : ∀ a, Q a → S a → V a}
  {ans : ∀ a, Ans a → (At a → F2) → F2}

/-- A computed sharing of columns among rows, together with a computed family of hash functions on labels. -/
structure USharing (L₀ Δ : ℕ) (e : α → Unif.Tree) (Win : ∀ a, Col a → Submodule F2 ((At a → F2) → F2))
    (cl : ∀ a, Col a → (P → S a) → Cl a) (Lst : ∀ a, (P → S a) → Submodule F2 ((At a → F2) → F2))
    (Fib : ∀ a, Col a × Cl a → Submodule F2 ((At a → F2) → F2)) (H : ∀ a, Q a → S a → V a) : Prop where
  atoms : Listed e At
  columns : Listed e Col
  classes : Listed e Cl
  labels : Listed e S
  ptime_cl : PTime (ext e fun a => Col a × (P → S a)) fun p => cl p.1 p.2.1 p.2.2
  uSpan_lst : USpan (ext e fun a => P → S a) fun p => Lst p.1 p.2
  uSpan_fib : USpan (ext e fun a => Col a × Cl a) fun p => Fib p.1 p.2
  ptime_hash : PTime e H
  lst_le : ∀ a w, Lst a w ≤ degLE _ F2 1
  fib_le : ∀ a x, Fib a x ≤ degLE _ F2 1
  sharing : ∀ a, IsSharing L₀ (Win a) (cl a) (Lst a) fun i c => Fib a (i, c)
  lt_card : ∀ a, L₀ < Nat.card (S a)
  collisions : ∀ a s s', s ≠ s' → {q | H a q s = H a q s'}.ncard ≤ Δ

namespace USharing

variable (hW : USharing L₀ Δ e Win cl Lst Fib H)
include hW

theorem labelSpace_le (a i c p s) : labelSpace (cl a) (Lst a) (fun i c => Fib a (i, c)) i c p s ≤ degLE _ F2 1 :=
  inf_le_of_left_le (hW.fib_le ..)

theorem shared_le (a i c p) : Shared L₀ (labelSpace (cl a) (Lst a) (fun i c => Fib a (i, c)) i c p) ≤ Fib a (i, c) :=
  shared_labelSpace_le (hW.lt_card a) i c p

variable {α' : Type u} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) {i : ∀ a, Col (φ a)}
  {c : ∀ a, Cl (φ a)} {p : α' → P} (hi : PTime e' i) (hc : PTime e' c) (hp : PTime e' p)
include hφ hi hc hp

theorem uSpan_labelSpace {s : ∀ a, S (φ a)} (hs : PTime e' s) :
    USpan e' fun a => labelSpace (cl (φ a)) (Lst (φ a)) (fun i c => Fib (φ a) (i, c)) (i a) (c a) (p a) (s a) := by
  have rows : Listed e' fun a => P → S (φ a) := .piConst _ (hW.labels.pull φ hφ)
  have hcl := hW.ptime_cl.pull _ (hφ.ext_map _)
  exact (USpan.inf_biInf (c := fun a w => cl (φ a) (i a) w = c a ∧ w (p a) = s a) (U := fun a => Lst (φ a))
    (.deg_const (hW.atoms.pull φ hφ) 1) rows (by ptime) (hW.uSpan_fib.pull (fun a => ⟨φ a, i a, c a⟩)
      (hφ.node (hi.pair hc))) (hW.uSpan_lst.pull _ (hφ.ext_map _)) (fun _ => hW.fib_le ..)
      fun _ _ => hW.lst_le ..).congr
    fun _ => by simp only [labelSpace, iInf_and]

theorem uSpan_shared :
    USpan e' fun a => Shared L₀ (labelSpace (cl (φ a)) (Lst (φ a)) (fun i c => Fib (φ a) (i, c)) (i a) (c a) (p a)) :=
  .shared (.deg_const (hW.atoms.pull φ hφ) 1) (hW.labels.pull φ hφ)
    (hW.uSpan_labelSpace (fun x : Σ a, S (φ a) => φ x.1) (hφ.pull _ ptree_ext) hi.weaken hc.weaken hp.weaken .var)
    (fun _ _ => hW.labelSpace_le ..) L₀ fun _ => hW.lt_card _

theorem uSpan_superPlayer {s : ∀ a, S (φ a)} {q : ∀ a, Q (φ a)} (hs : PTime e' s) (hq : PTime e' q) :
    USpan e' fun a => superPlayer L₀ (H (φ a))
      (labelSpace (cl (φ a)) (Lst (φ a)) (fun i c => Fib (φ a) (i, c)) (i a) (c a) (p a)) (s a) (q a) :=
  have hH := hW.ptime_hash.pull φ hφ
  .inf_biInf (.deg_const (hW.atoms.pull φ hφ) 1) (hW.labels.pull φ hφ) (by ptime) (hW.uSpan_shared φ hφ hi hc hp)
    (hW.uSpan_labelSpace (fun x : Σ a, S (φ a) => φ x.1) (hφ.pull _ ptree_ext) hi.weaken hc.weaken hp.weaken .var)
    (fun _ => (hW.shared_le ..).trans (hW.fib_le ..)) fun _ _ => hW.labelSpace_le ..

omit hφ hi hc hp

/-- The calls in parallel, one per fibre, `p` and label. -/
theorem exists_parts (h : USplitPiecesAt.{u} j A (L₀ * Δ) D A' D' t₀) (hI : Listed e W) (hA : Listed e Ans)
    (ht : PTime e t) (hm : PTime e m) (bd : Budget e fun a => m a * t a)
    (size : ∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (Q a) ∧ 1 ≤ m a ∧ m a ≤ t a ^ A ∧ Fintype.card (W a) ≤ t a ^ A ∧
      Fintype.card (At a) ≤ 2 ^ m a) {σ : ∀ a, W a → Col a → (At a → F2) → F2}
    (hσ : UXC D (j + 1) (ext e fun a => W a × Col a) (fun p => m p.1) (fun p => t p.1 ^ A) (fun p => ans p.1)
      (fun p => Win p.1 p.2.2) fun p => σ p.1 p.2.1 p.2.2) :
    ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' j e (fun a => m a * t a) (fun a => t a ^ A')
        (fun a => Fintype.card (Col a × Cl a × P × S a) * (m a * t a)) Fib ans q ∧
      ∃ part : ∀ a, Col a × Cl a × P × S a → W a → Q a → (At a → F2) → F2,
        UXC D' (j + 1) (ext e fun a => (Col a × Cl a × P × S a) × W a × Q a) (fun p => m p.1 * t p.1)
          (fun p => t p.1 ^ A') (fun p => Sum.elim (ans p.1) (q p.1))
          (fun p => superPlayer L₀ (H p.1) (labelSpace (cl p.1) (Lst p.1) (fun i c => Fib p.1 (i, c)) p.2.1.1
            p.2.1.2.1 p.2.1.2.2.1) p.2.1.2.2.2 p.2.2.2)
          (fun p => part p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        ∀ a y ω, σ a ω y.1 = ∑ q, part a y ω q := by
  have hQ := hW.ptime_hash.listed
  have calls := hW.columns.prod (hW.classes.prod ((Listed.const P).prod hW.labels))
  let X (p : Σ a, Col a × Cl a × P × S a) :=
    labelSpace (cl p.1) (Lst p.1) (fun i c => Fib p.1 (i, c)) p.2.1 p.2.2.1 p.2.2.2.1
  obtain ⟨New, _, _, q, hask, part, hpart, hsum⟩ := h (ext e fun a => Col a × Cl a × P × S a) (fun p => At p.1)
    (fun p => Q p.1) (fun p => W p.1) (fun p => Ans p.1) (fun p => t p.1) (fun p => m p.1)
    (fun p => superPlayer L₀ (H p.1) (X p) p.2.2.2.2) (fun p => Shared L₀ (X p)) (fun p => ans p.1)
    ⟨hW.atoms.pull _ ptree_ext, hQ.pull _ ptree_ext,
      hW.uSpan_superPlayer (fun p : Σ p : Σ a, Col a × Cl a × P × S a, Q p.1 => p.1.1) PTree.self.fst.fst (by ptime)
        (by ptime) (by ptime) (by ptime) (by ptime),
      hW.uSpan_shared Sigma.fst ptree_ext (by ptime) (by ptime) (by ptime), fun _ _ => inf_le_left,
      fun _ => (hW.shared_le ..).trans (hW.fib_le ..),
      fun _ => shared_le_shared_superPlayer (hW.lt_card _) (hW.collisions _) ..⟩
    (hI.pull _ ptree_ext) (hA.pull _ ptree_ext) ht.weaken hm.weaken (bd.pull _ ptree_ext) (fun p => size p.1)
    (fun p ω => σ p.1 ω p.2.1)
    ((hσ.pull (fun p : Σ p : Σ a, Col a × Cl a × P × S a, W p.1 => ⟨p.1.1, p.2, p.1.2.1⟩)
      (PTree.self.fst.fst.node (PTree.self.snd.node PTree.self.fst.snd.fst))).mono le_rfl (fun _ => le_rfl)
      (fun _ => le_rfl) fun p => hW.sharing _ _ p.1.2.2.1 p.1.2.2.2.1)
  refine ⟨fun a => Σ y, New ⟨a, y⟩, inferInstance, inferInstance, fun a x => q ⟨a, x.1⟩ x.2,
    UAsks.sigma hA calls ?_, fun a y => part ⟨a, y⟩, ?_, fun a y => hsum ⟨a, y⟩⟩
  · exact hask.mono_windows (ρ := fun p _ => (p.2.1, p.2.2.1)) (by ptime) fun p _ => hW.shared_le ..
  exact (hpart.of_knows ((UKnows.sigma (w := ans) (q := q) hA hask.listed).pull _ ptree_ext)).pull
    (e' := ext e fun a => (Col a × Cl a × P × S a) × W a × Q a) (fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
    ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)

/-- The row lemma, stated with its parameters explicit. -/
theorem exists_rows {Tb Row Cell : α → Type} {ι : Type} [∀ a, Coded (Tb a)] [∀ a, Fintype (Tb a)] [∀ a, Coded (Row a)]
    [∀ a, Fintype (Row a)] [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)] [Coded ι] [Fintype ι] [∀ a, Fintype (V a)]
    [∀ a, Nonempty (Q a)] [∀ a, Nonempty (Col a)] [∀ a, Nonempty (Cl a)] [∀ a, Nonempty (Cell a)]
    [∀ a, Nonempty (V a)] (h : USplitPiecesAt.{u} j A (L₀ * Δ) D A' D' t₀) (hTb : Listed e Tb) (hA : Listed e Ans)
    (hCell : Listed e Cell) (hV : Listed e V) (ht : PTime e t) (hm : PTime e m) (bd : Budget e fun a => m a * t a)
    (size : ∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (Q a) ∧ 1 ≤ m a ∧ m a ≤ t a ^ A ∧
      Fintype.card (Tb a × Row a) ≤ t a ^ A ∧ Fintype.card (At a) ≤ 2 ^ m a) (pos : ∀ a, 0 < t a)
    {cell : ∀ a, Row a → ι → Cell a} {lab : ∀ a, Row a → P → S a} (hcell : PTime e cell) (hlab : PTime e lab)
    {set : P → Finset ι} (spec : ∀ a, Function.Injective (cell a) ∧
      ∀ τ τ₀ p, lab a τ p = lab a τ₀ p ↔ ∀ i : set p, cell a τ i = cell a τ₀ i)
    {G : (P → F2) → (ι → F2) → F2} {r : ℕ} (hdeg : ∀ z, DegLE (G z) r)
    (hG : ∀ a α z, G (fun p => z p + a * monom (set p) α) α + G z α = a * ∏ i, α i) {N : α → ℕ} (hN : PTime e N)
    (le : ∀ a, Fintype.card (Col a) * Fintype.card (Cl a) * (2 ^ Fintype.card ι * Fintype.card (Cell a) ^ r *
      (2 ^ Fintype.card P * (Fintype.card (Q a) * Fintype.card (V a)) ^ Fintype.card P)) ≤ N a)
    {σ : ∀ a, Tb a → Row a → Col a → (At a → F2) → F2}
    (hσ : UXC D (j + 1) (ext e fun a => Tb a × Row a × Col a) (fun p => m p.1) (fun p => t p.1 ^ A) (fun p => ans p.1)
      (fun p => Win p.1 p.2.2.2) fun p => σ p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' j e (fun a => m a * t a) (fun a => t a ^ A')
        (fun a => Fintype.card (Col a × Cl a × P × S a) * (m a * t a)) Fib ans q ∧
      ∃ (π : ∀ a, Tb a → Fin (N a) → (At a → F2) → F2) (fib : ∀ a, Fin (N a) → Col a × Cl a)
        (χ : ∀ a, Row a → Fin (N a) → F2), PTime e fib ∧ PTime e χ ∧
        UXC D' (j + 1) (ext e fun a => Tb a × Fin (N a)) (fun p => Fintype.card P * (m p.1 * t p.1))
          (fun p => Fintype.card (Row p.1) * (t p.1 ^ A') ^ Fintype.card P) (fun p => Sum.elim (ans p.1) (q p.1))
          (fun p => Fib p.1 (fib p.1 p.2.2)) (fun p => π p.1 p.2.1 p.2.2) ∧
        UXC D' (j + 1) (ext e fun a => Tb a × Row a) (fun p => Fintype.card P * (m p.1 * t p.1))
          (fun p => Fintype.card (Col p.1) * (Fintype.card (Row p.1) *
            (2 ^ Fintype.card P * (Fintype.card (Q p.1) * t p.1 ^ A') ^ Fintype.card P)))
          (fun p => Sum.elim (ans p.1) (q p.1)) (fun p => Lst p.1 (lab p.1 p.2.2))
          fun p => ∑ i, σ p.1 p.2.1 p.2.2 i + ∑ x, χ p.1 p.2.2 x • π p.1 p.2.1 x := by
  classical
  have hCol := hW.columns
  have hCl := hW.classes
  have hH := hW.ptime_hash
  have hcl := hW.ptime_cl
  have hQ := hH.listed
  have hRow := hcell.listed
  obtain ⟨New, _, _, q, hask, part, hpart, hsum⟩ := hW.exists_parts h (hTb.prod hRow) hA ht hm bd size
    (σ := fun a ω i => σ a ω.1 ω.2 i) (hσ.pull (fun p : Σ a, (Tb a × Row a) × Col a => ⟨p.1, p.2.1.1, p.2.1.2, p.2.2⟩)
      (PTree.self.fst.node (show PTime _ _ by ptime)))
  obtain ⟨co, hco⟩ := exists_coeff₂ hdeg
  have hT {β : α → Type} [∀ a, Coded (β a)] [∀ a, Finite (β a)] (hβ : Listed e β) :
      Listed e fun a => Σ T : Finset P, T → β a :=
    .sigma (.const _) (.fun_of_card_le (by ptime) (by ptime) fun _ => Finite.card_subtype_le _)
  have views : Listed e fun a => RowView ι P (Cell a) (Q a) (V a) r :=
    .prod (.sigma (.const _) (.fun_of_card_le (by ptime) (by ptime) fun _ => Finite.card_subtype_le _))
      (hT (hQ.prod hV))
  have : ∀ a, Nonempty (RowView ι P (Cell a) (Q a) (V a) r) := fun _ =>
    ⟨⟨⟨∅, Nat.zero_le r⟩, fun _ => Classical.arbitrary _⟩, ∅, fun _ => Classical.arbitrary _⟩
  obtain ⟨φ, ψ, hφ, hψ, inv⟩ := ((hCol.prod hCl).prod views).exists_retraction (.fin hN) fun a => by
    rw [Nat.card_eq_fintype_card, Nat.card_fin, Fintype.card_prod, Fintype.card_prod (Col a)]
    exact (Nat.mul_le_mul_left _ (card_rowView_le r)).trans (le a)
  have choices := hT hQ
  let g (a) (k : Tb a) (y : (Col a × Cl a) × RowView ι P (Cell a) (Q a) (V a) r) : (At a → F2) → F2 :=
    Rows.piece (cell a) (lab a) (H a) (fun τ₀ p => part a (y.1.1, y.1.2, p, lab a τ₀ p) (k, τ₀)) co y.2
  refine ⟨New, _, _, q, hask, fun a k x => g a k (ψ a x), fun a x => (ψ a x).1,
    fun a τ x => ∑ z : Col a × {I : Finset ι // #I ≤ r} × Σ T : Finset P, T → Q a,
      if x = φ a ((z.1, cl a z.1 (lab a τ)), ⟨z.2.1, fun i => cell a τ i⟩,
        ⟨z.2.2.1, fun p => (z.2.2.2 p, H a (z.2.2.2 p) (lab a τ p))⟩) then 1 else 0,
    by ptime, by ptime, ?_, ?_⟩
  · refine uxc_piece (by ptime) (by ptime) (by ptime) (fun _ => pow_pos (pos _) _) ?_ co (by ptime)
    exact (hpart.pull (fun p : Σ p : Σ a, Tb a × Fin (N a), Row p.1 × P × Q p.1 => ⟨p.1.1,
        ((ψ _ p.1.2.2).1.1, (ψ _ p.1.2.2).1.2, p.2.2.1, lab _ p.2.1 p.2.2.1), (p.1.2.1, p.2.1), p.2.2.2⟩)
      (PTree.self.fst.fst.node (show PTime _ _ by ptime))).mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
      fun _ => inf_le_of_left_le (hW.shared_le ..)
  refine UXC.congr (UXC.sum_univ (ι := fun p : Σ a, Tb a × Row a => Col p.1) (f := fun p i => ∑ τ₀, fun x => G
    (fun y => Rows.shifted (lab p.1) (H p.1) (fun τ₀ y => part p.1 (i, cl p.1 i (lab p.1 p.2.2), y, lab p.1 τ₀ y)
      (p.2.1, τ₀)) p.2.2 τ₀ y x) (Rows.agree (cell p.1) p.2.2 τ₀)) (by ptime) ?_) fun ⟨a, k, τ⟩ => ?_
  · refine uxc_sum_shifted (by ptime) (by ptime) (by ptime) (fun _ => pow_pos (pos _) _) G (by ptime) ?_
    exact (hpart.pull (fun p : {_p : Σ p : Σ p : Σ a, Tb a × Row a, Col p.1, Row p.1.1 × P × Q p.1.1 // _} =>
        ⟨p.1.1.1.1, (p.1.1.2, cl _ p.1.1.2 (lab _ p.1.1.1.2.2), p.1.2.2.1, lab _ p.1.2.1 p.1.2.2.1),
          (p.1.1.1.2.1, p.1.2.1), p.1.2.2.2⟩)
      (PTree.self.fst.fst.fst.node (show PTime _ _ by ptime))).mono le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
      fun p => superPlayer_labelSpace_le p.2.1 p.2.2
  · simp only [sum_smul]
    rw [sum_comm]
    simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, inv, Fintype.sum_prod_type,
      Fintype.sum_sigma, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Rows.add_sum_piece (σ := fun τ₀ => σ a k τ₀ i) (spec a).1 (spec a).2 hG hco
      (fun τ₀ p => hsum a (i, _, p, _) (k, τ₀)) τ

end USharing

end Pke.UNormalForm
