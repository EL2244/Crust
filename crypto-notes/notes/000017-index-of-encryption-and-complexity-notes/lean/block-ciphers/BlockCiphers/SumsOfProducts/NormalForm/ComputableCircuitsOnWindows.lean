import BlockCiphers.SumsOfProducts.NormalForm.ComputableSubspaces

/-! The XORs of circuits on a window (`UXC`) are defined by levels. Level zero holds polynomial-time polynomials of
bounded degree in the window; each further level sums gates, which are polynomial-time functions of the answers and
of XORs from the level below. The class is monotone in its parameters and closed under case distinctions. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- `f` is obtained by applying a computed function to the word `w`. -/
def UDet {α : Type u} (e : α → Unif.Tree) {Ω ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]
    (w : ∀ a, ι a → Ω a → F2) (f : ∀ a, Ω a → F2) : Prop :=
  ∃ Φ : ∀ a, (ι a → F2) → F2, PEval e Φ ∧ ∀ a x, f a x = Φ a fun i => w a i x

/-- Computed XORs of `j`-circuits. Level zero consists of the polynomials of degree `D` in elements of `U`.
Each further level consists of the sums of at most `s` gates, where a gate is a computed function of the
answers `ans` and of at most `m` XORs from the previous level. -/
def UXC (D : ℕ) : ℕ → ∀ {α : Type u} (_ : α → Unif.Tree) {Ω Ans : α → Type} [∀ a, Coded (Ω a)] [∀ a, Coded (Ans a)]
    [∀ a, Finite (Ans a)] (_ _ : α → ℕ) (_ : ∀ a, Ans a → Ω a → F2) (_ : ∀ a, Submodule F2 (Ω a → F2))
    (_ : ∀ a, Ω a → F2), Prop
  | 0, _, e, _, _, _, _, _, _, _, _, U, f => PEval e f ∧ ∀ a, f a ∈ NormalForm.Poly D (U a)
  | j + 1, α, e, Ω, _, _, _, _, m, s, ans, U, f =>
    ∃ (G : α → Type) (_ : ∀ a, Coded (G a)) (_ : ∀ a, Fintype (G a)) (c : ∀ a, G a → Ω a → F2),
      Listed e G ∧ (∀ a, Fintype.card (G a) ≤ s a ∧ f a = ∑ g, c a g) ∧
      ∃ (ι : (Σ a, G a) → Type) (_ : ∀ p, Coded (ι p)) (_ : ∀ p, Fintype (ι p)) (w : ∀ p, ι p → Ω p.1 → F2),
        Listed (ext e G) ι ∧ (∀ p, Fintype.card (ι p) ≤ m p.1) ∧
        UXC D j (ext (ext e G) ι) (fun p => m p.1.1) (fun p => s p.1.1) (fun p => ans p.1.1) (fun p => U p.1.1)
          (fun p => w p.1 p.2) ∧
        UDet (ext e G) (fun p => Sum.elim (ans p.1) (w p)) fun p => c p.1 p.2

variable {α : Type u} {α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Ω Ans Ans' ι κ : α → Type} [∀ a, Coded (Ω a)]
  [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] [∀ a, Coded (Ans' a)] [∀ a, Finite (Ans' a)] [∀ a, Coded (ι a)]
  [∀ a, Coded (κ a)]

/-- A computed gate that takes at most `m` XORs of `j`-circuits as inputs. -/
def UGate (D j : ℕ) (e : α → Unif.Tree) (m s : α → ℕ) (ans : ∀ a, Ans a → Ω a → F2) (U : ∀ a, Submodule F2 (Ω a → F2))
    (f : ∀ a, Ω a → F2) : Prop :=
  ∃ (ι : α → Type) (_ : ∀ a, Coded (ι a)) (_ : ∀ a, Fintype (ι a)) (w : ∀ a, ι a → Ω a → F2),
    Listed e ι ∧ (∀ a, Fintype.card (ι a) ≤ m a) ∧
    UXC D j (ext e ι) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1) (fun p => w p.1 p.2) ∧
    UDet e (fun a => Sum.elim (ans a) (w a)) f

/-- The word `w` is listed, and its entries are computed from the word `w'`. -/
def UKnows (e : α → Unif.Tree) (w' : ∀ a, Ans' a → Ω a → F2) (w : ∀ a, Ans a → Ω a → F2) : Prop :=
  Listed e Ans ∧ UDet (ext e Ans) (fun p => w' p.1) fun p => w p.1 p.2

variable {D D' j j' : ℕ} {m m' s s' : α → ℕ} {ans : ∀ a, Ans a → Ω a → F2} {ans' : ∀ a, Ans' a → Ω a → F2}
  {U U' : ∀ a, Submodule F2 (Ω a → F2)} {f g : ∀ a, Ω a → F2}

theorem uxc_zero : UXC D 0 e m s ans U f ↔ PEval e f ∧ ∀ a, f a ∈ NormalForm.Poly D (U a) := Iff.rfl
theorem uxc_succ : UXC D (j + 1) e m s ans U f ↔
    ∃ (G : α → Type) (_ : ∀ a, Coded (G a)) (_ : ∀ a, Fintype (G a)) (c : ∀ a, G a → Ω a → F2),
      Listed e G ∧ (∀ a, Fintype.card (G a) ≤ s a ∧ f a = ∑ g, c a g) ∧
      UGate D j (ext e G) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1) fun p => c p.1 p.2 :=
  Iff.rfl

section Det
variable [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] {w : ∀ a, ι a → Ω a → F2} {w' : ∀ a, κ a → Ω a → F2}
omit [∀ a, Coded (Ω a)]
theorem UDet.congr (h : UDet e w f) (eq : ∀ a, g a = f a) : UDet e w g := (funext eq : g = f) ▸ h
theorem UDet.congr_word {w₁ : ∀ a, ι a → Ω a → F2} (h : UDet e w f) (eq : ∀ a, w₁ a = w a) : UDet e w₁ f :=
  (funext eq : w₁ = w) ▸ h
theorem UDet.pull (h : UDet e w f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UDet e' (fun a => w (φ a)) fun a => f (φ a) :=
  let ⟨Φ, hΦ, eq⟩ := h
  ⟨fun a => Φ (φ a), hΦ.pull φ hφ, fun a => eq (φ a)⟩
theorem UDet.entry {i : ∀ a, ι a} (hi : PTime e i) : UDet e w fun a => w a (i a) :=
  ⟨fun a y => y (i a), by unfold PEval; ptime, fun _ _ => rfl⟩
theorem UDet.fixed {c : α → F2} (hc : PTime e c) : UDet e w fun a _ => c a :=
  ⟨fun a _ => c a, hc.weaken, fun _ _ => rfl⟩
theorem UDet.add (hf : UDet e w f) (hg : UDet e w g) : UDet e w fun a => f a + g a :=
  let ⟨Φ, hΦ, eq⟩ := hf
  let ⟨Ψ, hΨ, eq'⟩ := hg
  ⟨fun a y => Φ a y + Ψ a y, PTime.add (.const _) hΦ hΨ, fun a x => congrArg₂ (· + ·) (eq a x) (eq' a x)⟩
theorem UDet.mul (hf : UDet e w f) (hg : UDet e w g) : UDet e w fun a => f a * g a :=
  let ⟨Φ, hΦ, eq⟩ := hf
  let ⟨Ψ, hΨ, eq'⟩ := hg
  ⟨fun a y => Φ a y * Ψ a y, PTime.mul (.const _) hΦ hΨ, fun a x => congrArg₂ (· * ·) (eq a x) (eq' a x)⟩
theorem UDet.branch {c : α → Prop} (hc : PDec e c) (yes : UDet (sub e c) (fun p => w p.1) fun p => f p.1)
    (no : UDet (sub e fun a => ¬c a) (fun p => w p.1) fun p => f p.1) : UDet e w f := by
  obtain ⟨Φ₁, h₁, eq₁⟩ := yes
  obtain ⟨Φ₂, h₂, eq₂⟩ := no
  obtain ⟨Φ, rfl, rfl⟩ := exists_glue (B := fun a => (ι a → F2) → F2) Φ₁ Φ₂
  exact ⟨Φ, .branch hc h₁ h₂, fun a => (em (c a)).elim (fun h => eq₁ ⟨a, h⟩) fun h => eq₂ ⟨a, h⟩⟩
theorem UDet.dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → Ω a → F2} {g : ∀ a, ¬c a → Ω a → F2}
    (hc : PDec e c) (hf : UDet (sub e c) (fun p => w p.1) fun p => f p.1 p.2)
    (hg : UDet (sub e fun a => ¬c a) (fun p => w p.1) fun p => g p.1 p.2) :
    UDet e w fun a => if h : c a then f a h else g a h :=
  .branch hc (hf.congr fun p => dite_eq_left p.2) (hg.congr fun p => dite_eq_right p.2)
theorem UDet.sum {I : α → Type} [∀ a, Coded (I a)] {T : ∀ a, Finset (I a)} {f : ∀ a, I a → Ω a → F2} (hT : PTime e T)
    (h : UDet (ext e I) (fun p => w p.1) fun p => f p.1 p.2) : UDet e w fun a => ∑ i ∈ T a, f a i := by
  obtain ⟨Φ, hΦ, eq⟩ := h
  exact ⟨fun a y => ∑ i ∈ T a, Φ ⟨a, i⟩ y, by unfold PEval at *; ptime,
    fun a x => (Finset.sum_apply ..).trans (Finset.sum_congr rfl fun i _ => eq ⟨a, i⟩ x)⟩
theorem UDet.prod {I : α → Type} [∀ a, Coded (I a)] {T : ∀ a, Finset (I a)} {f : ∀ a, I a → Ω a → F2} (hT : PTime e T)
    (h : UDet (ext e I) (fun p => w p.1) fun p => f p.1 p.2) : UDet e w fun a => ∏ i ∈ T a, f a i := by
  obtain ⟨Φ, hΦ, eq⟩ := h
  exact ⟨fun a y => ∏ i ∈ T a, Φ ⟨a, i⟩ y, by unfold PEval at *; ptime,
    fun a x => (Finset.prod_apply ..).trans (Finset.prod_congr rfl fun i _ => eq ⟨a, i⟩ x)⟩
/-- Computed functions of words compose. The listing of the positions of `w` may use the positions of `w'`. -/
theorem UDet.comp (h : UDet e w f) (hι : Listed (ext e fun a => κ a → F2) fun p => ι p.1)
    (hw : UDet (ext e ι) (fun p => w' p.1) fun p => w p.1 p.2) : UDet e w' f := by
  obtain ⟨Φ, hΦ, eq⟩ := h
  obtain ⟨Ψ, hΨ, eq'⟩ := hw
  exact ⟨fun a y => Φ a fun i => Ψ ⟨a, i⟩ y, by unfold PEval at *; ptime,
    fun a x => (eq a x).trans (congrArg _ (funext fun i => eq' ⟨a, i⟩ x))⟩
theorem UDet.of_knows (h : UDet e w f) (hw : UKnows e w' w) : UDet e w' f := h.comp (hw.1.pull _ ptree_ext) hw.2
/-- A computed function of `w` remains one when entries are appended to the word, by ignoring them. -/
theorem UDet.inl (h : UDet e w f) : UDet e (fun a => Sum.elim (w a) (w' a)) f :=
  h.comp PTime.var.listed.of_sum_left (.entry PTime.var.inl)
/-- Substituting computed values for the second part of the word. -/
theorem UDet.exists_fix (h : UDet e (fun a => Sum.elim (w a) (w' a)) f) :
    ∃ F : ∀ a, (κ a → F2) → Ω a → F2, UDet (ext e fun a => κ a → F2) (fun p => w p.1) (fun p => F p.1 p.2) ∧
      ∀ a x, f a x = F a (fun k => w' a k x) x := by
  obtain ⟨Φ, hΦ, eq⟩ := h
  refine ⟨fun a b x => Φ a (Sum.elim (fun i => w a i x) b), ⟨fun p y => Φ p.1 (Sum.elim y p.2),
    PTime.substAlong (f := Φ) hΦ _ (ptree_ext.pull _ ptree_ext) (.sumElimTable .var PTime.var.weaken),
    fun _ _ => rfl⟩, fun a x => (eq a x).trans ?_⟩
  exact congrArg _ (funext fun s => by cases s <;> rfl)
/-- Cases on a variable that ranges over a sum of types. -/
theorem UDet.sumElim {I J : α → Type} [∀ a, Coded (I a)] [∀ a, Coded (J a)] {f : ∀ a, I a → Ω a → F2}
    {g : ∀ a, J a → Ω a → F2} (hf : UDet (ext e I) (fun p => w p.1) fun p => f p.1 p.2)
    (hg : UDet (ext e J) (fun p => w p.1) fun p => g p.1 p.2) :
    UDet (ext e fun a => I a ⊕ J a) (fun p => w p.1) fun p => Sum.elim (f p.1) (g p.1) p.2 := by
  obtain ⟨Φ, hΦ, eq⟩ := hf
  obtain ⟨Ψ, hΨ, eq'⟩ := hg
  refine ⟨fun p y => Sum.elim (fun i => Φ ⟨p.1, i⟩ y) (fun j => Ψ ⟨p.1, j⟩ y) p.2, by unfold PEval at *; ptime, ?_⟩
  rintro ⟨a, i | j⟩ x
  exacts [eq ⟨a, i⟩ x, eq' ⟨a, j⟩ x]
theorem UKnows.trans {I : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)] {w'' : ∀ a, I a → Ω a → F2}
    (h' : UKnows e w'' w') (h : UKnows e w' w) : UKnows e w'' w :=
  ⟨h.1, h.2.comp (h'.1.pull _ (ptree_ext.pull _ ptree_ext))
    (h'.2.pull (fun p : Σ p : Σ a, ι a, κ p.1 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map κ))⟩
theorem UKnows.pull (h : UKnows e w' w) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UKnows e' (fun a => w' (φ a)) fun a => w (φ a) :=
  ⟨h.1.pull φ hφ, h.2.pull (fun p : Σ a, ι (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map ι)⟩
/-- `w` is computed from `w'` if each entry of `w` occurs in `w'` at a computed position. -/
theorem UKnows.of_map (h : Listed e ι) {ρ : ∀ a, ι a → κ a} (hρ : PTime (ext e ι) fun p => ρ p.1 p.2)
    (eq : ∀ a i, w a i = w' a (ρ a i)) : UKnows e w' w := ⟨h, (UDet.entry hρ).congr fun p => eq p.1 p.2⟩
theorem UKnows.inl (h : Listed e ι) : UKnows e (fun a => Sum.elim (w a) (w' a)) w :=
  .of_map h (ρ := fun _ => .inl) PTime.var.inl fun _ _ => rfl
theorem UKnows.inr (h : Listed e κ) : UKnows e (fun a => Sum.elim (w a) (w' a)) w' :=
  .of_map h (ρ := fun _ => .inr) PTime.var.inr fun _ _ => rfl
variable {I : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)] {w'' : ∀ a, I a → Ω a → F2}
theorem UKnows.sumElim (h : UKnows e w'' w) (h' : UKnows e w'' w') : UKnows e w'' fun a => Sum.elim (w a) (w' a) :=
  ⟨h.1.sum h'.1, h.2.sumElim h'.2⟩
theorem UKnows.weaken (h : UKnows e w' w) : UKnows e (fun a => Sum.elim (w' a) (w'' a)) w := ⟨h.1, h.2.inl⟩
/-- One may exchange the first part of a word for any word from which that part is computed. -/
theorem UKnows.sumMap (h : UKnows e w' w) (hI : Listed e I) :
    UKnows e (fun a => Sum.elim (w' a) (w'' a)) fun a => Sum.elim (w a) (w'' a) := h.weaken.sumElim (.inr hI)
theorem UKnows.assoc (h : Listed e ι) (h' : Listed e κ) (h'' : Listed e I) :
    UKnows e (fun a => Sum.elim (w a) (Sum.elim (w' a) (w'' a))) fun a => Sum.elim (Sum.elim (w a) (w' a)) (w'' a) :=
  ((UKnows.inl h).sumElim ((UKnows.inr (h'.sum h'')).trans (.inl h'))).sumElim
    ((UKnows.inr (h'.sum h'')).trans (.inr h''))
/-- The word of any single member of a family is part of the collection of the words `q` of all members. -/
theorem UKnows.sigma {New : (Σ a, κ a) → Type} [∀ p, Coded (New p)] [∀ p, Finite (New p)]
    {q : ∀ p, New p → Ω p.1 → F2} (hι : Listed e ι) (h : Listed (ext e κ) New) :
    UKnows (ext e κ) (fun p => Sum.elim (w p.1) fun x : Σ k, New ⟨p.1, k⟩ => q ⟨p.1, x.1⟩ x.2)
      fun p => Sum.elim (w p.1) (q p) :=
  (UKnows.inl (hι.pull _ ptree_ext)).sumElim (.of_map h (ρ := fun p i => .inr ⟨p.2, i⟩) (by ptime) fun _ _ => rfl)
end Det

/-! ## Varying the parameters, the sizes and the answers -/

theorem UXC.congr (h : UXC D j e m s ans U f) (eq : ∀ a, g a = f a) : UXC D j e m s ans U g :=
  (funext eq : g = f) ▸ h

theorem UXC.pull (h : UXC D j e m s ans U f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UXC D j e' (fun a => m (φ a)) (fun a => s (φ a)) (fun a => ans (φ a)) (fun a => U (φ a)) fun a => f (φ a) := by
  induction j generalizing α α' with
  | zero => exact ⟨h.1.pull φ hφ, fun a => h.2 (φ a)⟩
  | succ j ih =>
    obtain ⟨G, _, _, c, hG, sum, ι, _, _, w, hι, card, hw, hc⟩ := h
    let ψ (p : Σ a, G (φ a)) : Σ a, G a := ⟨φ p.1, p.2⟩
    have hψ : PTree (ext e' fun a => G (φ a)) fun p => ext e G (ψ p) := hφ.ext_map G
    exact ⟨fun a => G (φ a), _, _, fun a => c (φ a), hG.pull φ hφ, fun a => sum (φ a), fun p => ι (ψ p), _, _,
      fun p => w (ψ p), hι.pull ψ hψ, fun p => card (ψ p),
      ih hw (fun p : Σ p, ι (ψ p) => ⟨ψ p.1, p.2⟩) (hψ.ext_map ι), hc.pull ψ hψ⟩
theorem UGate.pull (h : UGate D j e m s ans U f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UGate D j e' (fun a => m (φ a)) (fun a => s (φ a)) (fun a => ans (φ a)) (fun a => U (φ a)) fun a => f (φ a) :=
  let ⟨ι, _, _, w, hι, card, hw, hf⟩ := h
  ⟨fun a => ι (φ a), _, _, fun a => w (φ a), hι.pull φ hφ, fun a => card (φ a),
    hw.pull (fun p : Σ a, ι (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map ι), hf.pull φ hφ⟩

theorem UXC.mono (h : UXC D j e m s ans U f) (hD : D ≤ D') (hm : ∀ a, m a ≤ m' a) (hs : ∀ a, s a ≤ s' a)
    (hU : ∀ a, U a ≤ U' a) : UXC D' j e m' s' ans U' f := by
  induction j generalizing α with
  | zero => exact ⟨h.1, fun a => Poly.mono hD (hU a) (h.2 a)⟩
  | succ j ih =>
    obtain ⟨G, _, _, c, hG, sum, ι, _, _, w, hι, card, hw, hc⟩ := h
    exact ⟨G, _, _, c, hG, fun a => ⟨(sum a).1.trans (hs a), (sum a).2⟩, ι, _, _, w, hι,
      fun p => (card p).trans (hm p.1), ih hw (fun p => hm p.1.1) (fun p => hs p.1.1) fun p => hU p.1.1, hc⟩
theorem UGate.mono (h : UGate D j e m s ans U f) (hD : D ≤ D') (hm : ∀ a, m a ≤ m' a) (hs : ∀ a, s a ≤ s' a)
    (hU : ∀ a, U a ≤ U' a) : UGate D' j e m' s' ans U' f :=
  let ⟨ι, _, _, w, hι, card, hw, hf⟩ := h
  ⟨ι, _, _, w, hι, fun a => (card a).trans (hm a),
    hw.mono hD (fun p => hm p.1) (fun p => hs p.1) fun p => hU p.1, hf⟩

theorem UXC.of_knows (h : UXC D j e m s ans U f) (hk : UKnows e ans' ans) : UXC D j e m s ans' U f := by
  induction j generalizing α with
  | zero => exact h
  | succ j ih =>
    obtain ⟨G, _, _, c, hG, sum, ι, _, _, w, hι, card, hw, hc⟩ := h
    have hk' := hk.pull _ (ptree_ext (ι := G))
    exact ⟨G, _, _, c, hG, sum, ι, _, _, w, hι, card, ih hw (hk'.pull _ ptree_ext), hc.of_knows (hk'.sumMap hι)⟩
theorem UGate.of_knows (h : UGate D j e m s ans U f) (hk : UKnows e ans' ans) : UGate D j e m s ans' U f :=
  let ⟨ι, _, _, w, hι, card, hw, hf⟩ := h
  ⟨ι, _, _, w, hι, card, hw.of_knows (hk.pull _ ptree_ext), hf.of_knows (hk.sumMap hι)⟩

/-! ## The levels -/

theorem UXC.zero : UXC D j e m s ans U fun _ => 0 := by
  induction j generalizing α with
  | zero => exact ⟨PTime.const (0 : F2), fun _ => Submodule.zero_mem _⟩
  | succ j ih =>
    exact ⟨fun _ => Empty, inferInstance, inferInstance, fun _ _ => 0, .const _, by simp, fun _ => Empty,
      inferInstance, inferInstance, fun _ _ => 0, .const _, by simp, ih, .fixed (.const 0)⟩
theorem UXC.of_gate (hs : ∀ a, 1 ≤ s a) (h : UGate D j e m s ans U f) : UXC D (j + 1) e m s ans U f :=
  uxc_succ.2 ⟨fun _ => Unit, inferInstance, inferInstance, fun a _ => f a, .const _, by simpa using hs,
    h.pull _ ptree_ext⟩
theorem UGate.of_uxc (hm : ∀ a, 1 ≤ m a) (h : UXC D j e m s ans U f) : UGate D j e m s ans U f :=
  ⟨fun _ => Unit, inferInstance, inferInstance, fun a _ => f a, .const _, by simpa using hm, h.pull _ ptree_ext,
    .entry (w := fun a => Sum.elim (ans a) fun _ : Unit => f a) (PTime.const ()).inr⟩
theorem UXC.mono_level (h : UXC D j e m s ans U f) (hm : ∀ a, 1 ≤ m a) (hs : ∀ a, 1 ≤ s a) (hj : j ≤ j') :
    UXC D j' e m s ans U f := by
  induction hj with
  | refl => exact h
  | step _ ih => exact .of_gate hs (.of_uxc hm ih)

/-! ## Definition by cases -/

theorem UXC.branch {c : α → Prop} (hc : PDec e c)
    (yes : UXC D j (sub e c) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1) fun p => f p.1)
    (no : UXC D j (sub e fun a => ¬c a) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1)
      fun p => f p.1) : UXC D j e m s ans U f := by
  induction j generalizing α with
  | zero => exact ⟨.branch hc yes.1 no.1, fun a => (em (c a)).elim (fun h => yes.2 ⟨a, h⟩) fun h => no.2 ⟨a, h⟩⟩
  | succ j ih =>
    -- glue together the gates from both cases
    obtain ⟨G₁, cG₁, fG₁, g₁, hG₁, sum₁, gate₁⟩ := uxc_succ.1 yes
    obtain ⟨G₂, cG₂, fG₂, g₂, hG₂, sum₂, gate₂⟩ := uxc_succ.1 no
    obtain ⟨G, rfl, rfl⟩ := exists_glue (B := fun _ => Type) G₁ G₂
    obtain ⟨cG, rfl, rfl⟩ := exists_glue (B := fun a => Coded (G a)) cG₁ cG₂
    obtain ⟨fG, rfl, rfl⟩ := exists_glue (B := fun a => Fintype (G a)) fG₁ fG₂
    obtain ⟨g, rfl, rfl⟩ := exists_glue (B := fun a => G a → Ω a → F2) g₁ g₂
    -- glue the inputs of these gates in the same way
    obtain ⟨ι₁, cι₁, fι₁, w₁, hι₁, card₁, hw₁, det₁⟩ := gate₁.pull _ ptree_sub_ext
    obtain ⟨ι₂, cι₂, fι₂, w₂, hι₂, card₂, hw₂, det₂⟩ := gate₂.pull _ (ptree_sub_ext (c := fun a => ¬c a))
    obtain ⟨ι, rfl, rfl⟩ := exists_glue (c := fun p : Σ a, G a => c p.1) (B := fun _ => Type) ι₁ ι₂
    obtain ⟨cι, rfl, rfl⟩ := exists_glue (c := fun p => c p.1) (B := fun p => Coded (ι p)) cι₁ cι₂
    obtain ⟨fι, rfl, rfl⟩ := exists_glue (c := fun p => c p.1) (B := fun p => Fintype (ι p)) fι₁ fι₂
    obtain ⟨w, rfl, rfl⟩ := exists_glue (c := fun p => c p.1) (B := fun p => ι p → Ω p.1 → F2) w₁ w₂
    exact ⟨G, cG, fG, g, hc.branch hG₁ hG₂, fun a => (em (c a)).elim (fun h => sum₁ ⟨a, h⟩) fun h => sum₂ ⟨a, h⟩,
      ι, cι, fι, w, hc.weaken.branch hι₁ hι₂,
      fun p => (em (c p.1)).elim (fun h => card₁ ⟨p, h⟩) fun h => card₂ ⟨p, h⟩,
      ih hc.weaken.weaken (hw₁.pull _ (ptree_sub_ext (c := fun p : Σ a, G a => c p.1)))
        (hw₂.pull _ (ptree_sub_ext (c := fun p : Σ a, G a => ¬c p.1))), .branch hc.weaken det₁ det₂⟩
theorem UXC.dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → Ω a → F2} {g : ∀ a, ¬c a → Ω a → F2}
    (hc : PDec e c)
    (hf : UXC D j (sub e c) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1) fun p => f p.1 p.2)
    (hg : UXC D j (sub e fun a => ¬c a) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1)
      fun p => g p.1 p.2) : UXC D j e m s ans U fun a => if h : c a then f a h else g a h :=
  .branch hc (hf.congr fun p => dite_eq_left p.2) (hg.congr fun p => dite_eq_right p.2)
theorem UXC.smul {c : α → F2} (hc : PTime e c) (h : UXC D j e m s ans U f) :
    UXC D j e m s ans U fun a => c a • f a :=
  .branch (.eq hc (.const 1)) ((h.pull _ ptree_sub).congr fun p => by rw [p.2, one_smul])
    (UXC.zero.congr fun p => by rw [F2.eq_ite (c p.1), ite_eq_right p.2, zero_smul])

/-! ## Closure under sums -/

/-- Summation over all elements of a listed type. -/
theorem UXC.sum_univ [∀ a, Fintype (ι a)] {f : ∀ a, ι a → Ω a → F2} (hι : Listed e ι)
    (h : UXC D j (ext e ι) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1) fun p => f p.1 p.2) :
    UXC D j e m (fun a => Fintype.card (ι a) * s a) ans U fun a => ∑ i, f a i := by
  cases j with
  | zero =>
    obtain ⟨hf, mem⟩ := h
    refine ⟨?_, fun a => Submodule.sum_mem _ fun i _ => mem ⟨a, i⟩⟩
    unfold PEval at *
    simp only [Finset.sum_apply] at *
    ptime
  | succ j =>
    obtain ⟨G, _, _, c, hG, sum, gate⟩ := uxc_succ.1 h
    refine uxc_succ.2 ⟨fun a => Σ i, G ⟨a, i⟩, inferInstance, inferInstance, fun a g => c ⟨a, g.1⟩ g.2, hι.sigma hG,
      fun a => ⟨?_, ?_⟩, ?_⟩
    · rw [Fintype.card_sigma]
      exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (sum ⟨a, i⟩).1
    · rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (sum ⟨a, i⟩).2
    · exact (gate.pull _ (ptree_ext_sigma (δ := fun a i => G ⟨a, i⟩))).mono le_rfl (fun _ => le_rfl)
        (fun p => Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨p.2.1⟩)) fun _ => le_rfl
theorem UXC.sum {T : ∀ a, Finset (ι a)} {f : ∀ a, ι a → Ω a → F2} (hT : PTime e T)
    (h : UXC D j (sub (ext e ι) fun p => p.2 ∈ T p.1) (fun p => m p.1.1) (fun p => s p.1.1) (fun p => ans p.1.1)
      (fun p => U p.1.1) fun p => f p.1.1 p.1.2) :
    UXC D j e m (fun a => (T a).card * s a) ans U fun a => ∑ i ∈ T a, f a i :=
  ((sum_univ (f := fun a (i : T a) => f a i) (.coeFinset hT)
    (h.pull (fun p : Σ a, T a => ⟨⟨p.1, p.2⟩, p.2.2⟩) .self)).mono le_rfl (fun _ => le_rfl) (by simp)
    fun _ => le_rfl).congr fun a => (Finset.sum_coe_sort ..).symm

/-! ## Closure under products -/

/-- Multiplying at most `k` gates gives one gate that reads the inputs of all of them. -/
theorem UGate.prod_univ [∀ a, Fintype (ι a)] {f : ∀ a, ι a → Ω a → F2} {k : α → ℕ} (hι : Listed e ι)
    (hk : ∀ a, Fintype.card (ι a) ≤ k a)
    (h : UGate D j (ext e ι) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1)
      fun p => f p.1 p.2) : UGate D j e (fun a => k a * m a) s ans U fun a => ∏ i, f a i := by
  obtain ⟨I, _, _, w, hI, card, hw, hf⟩ := h
  refine ⟨fun a => Σ i, I ⟨a, i⟩, inferInstance, inferInstance, fun a x => w ⟨a, x.1⟩ x.2, hι.sigma hI, fun a => ?_, ?_,
    .prod (.univ hι) (hf.comp ?_ ?_)⟩
  · rw [Fintype.card_sigma]
    exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => card ⟨a, i⟩).trans (Nat.mul_le_mul_right _ (hk a))
  · exact (hw.pull _ (ptree_ext_sigma (δ := fun a i => I ⟨a, i⟩))).mono le_rfl
      (fun p => Nat.le_mul_of_pos_left _ ((Fintype.card_pos_iff.2 ⟨p.2.1⟩).trans_le (hk p.1))) (fun _ => le_rfl)
      fun _ => le_rfl
  · exact PTime.var.listed.of_sum_left.sum (hI.pull _ ptree_ext)
  · have place : PTime (ext (ext e ι) I) fun p => (.inr ⟨p.1.2, p.2⟩ : Ans p.1.1 ⊕ Σ i, I ⟨p.1.1, i⟩) := by ptime
    refine UDet.sumElim (e := ext e ι) (f := fun p => ans p.1) (g := w)
      (w := fun p => Sum.elim (ans p.1) fun x : Σ i, I ⟨p.1, i⟩ => w ⟨p.1, x.1⟩ x.2) ?_ ?_
    · exact (UDet.entry PTime.var.inl).congr fun _ => rfl
    · exact (UDet.entry place).congr fun _ => rfl
/-- Products with at most `k` factors, for a constant `k`. -/
theorem UXC.prod_univ [∀ a, Fintype (ι a)] {f : ∀ a, ι a → Ω a → F2} {k : ℕ} (hι : Listed e ι)
    (hk : ∀ a, Fintype.card (ι a) ≤ k) (hs : ∀ a, 1 ≤ s a)
    (h : UXC D (j + 1) (ext e ι) (fun p => m p.1) (fun p => s p.1) (fun p => ans p.1) (fun p => U p.1)
      fun p => f p.1 p.2) :
    UXC D (j + 1) e (fun a => k * m a) (fun a => s a ^ k) ans U fun a => ∏ i, f a i := by
  classical
  obtain ⟨G, _, _, c, hG, sum, gate⟩ := uxc_succ.1 h
  -- the gates of the product correspond to the ways of picking one gate from every factor
  have card (a) {n} (pos : 1 ≤ n) (le : ∀ i, Fintype.card (G ⟨a, i⟩) ≤ n) : Fintype.card (∀ i, G ⟨a, i⟩) ≤ n ^ k := by
    rw [Fintype.card_pi]
    exact (Finset.prod_le_pow_card _ _ _ fun i _ => le i).trans (Nat.pow_le_pow_right pos (hk a))
  have all : Listed e fun a => Σ i, G ⟨a, i⟩ := hι.sigma hG
  have listed : Listed e fun a => ∀ i, G ⟨a, i⟩ := by
    refine hι.pi hG ((((PTime.fintypeCard all).pbound.add (.const 1)).pow k).of_le fun a => ?_)
    rw [Nat.card_eq_fintype_card]
    exact card a (Nat.le_add_left ..) fun i =>
      (Fintype.card_le_of_injective _ (sigma_mk_injective (β := fun i => G ⟨a, i⟩))).trans (Nat.le_succ _)
  refine uxc_succ.2 ⟨fun a => ∀ i, G ⟨a, i⟩, inferInstance, inferInstance, fun a g => ∏ i, c ⟨a, i⟩ (g i), listed,
    fun a => ⟨card a (hs a) fun i => (sum ⟨a, i⟩).1, ?_⟩,
    UGate.prod_univ (hι.pull _ ptree_ext) (fun p => hk p.1) ?_⟩
  · rw [← Fintype.prod_sum]
    exact Finset.prod_congr rfl fun i _ => (sum ⟨a, i⟩).2
  · refine (gate.pull (fun p : Σ p : Σ a, ∀ i, G ⟨a, i⟩, ι p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2 p.2⟩)
      ((ptree_ext.ext_map ι).node (show PTime _ _ by ptime))).mono le_rfl (fun _ => le_rfl) (fun p => ?_)
      fun _ => le_rfl
    exact le_self_pow (hs _) ((Fintype.card_pos_iff.2 ⟨p.2⟩).trans_le (hk _)).ne'

end Pke.UNormalForm
