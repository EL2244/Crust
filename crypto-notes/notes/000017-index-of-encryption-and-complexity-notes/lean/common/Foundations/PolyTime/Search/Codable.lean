import Mathlib
import Foundations.PolyTime.Search.Numbering

/-! Defines codable properties of families of states, which hold exactly when small codes of the states are
computed. Proves closure under conjunction and existential quantification, and a theorem on iterating a step
under an invariant. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {e : α → Tree}

/-- Iteration of a step that is possible on every family of realized states. Here `R a i r s` means that at
stage `i` the state `s` is realized by the code `r`, and `N` is the relation between a state and its
successor. -/
theorem exists_realized_chain {σ : α → Type v} {R : ∀ a, ℕ → Tree → σ a → Prop} {N : ∀ a, ℕ → σ a → σ a → Prop}
    {n b : α → ℕ} {r₀ : α → Tree} {s₀ : ∀ a, σ a} (hb : PBound e b) (h₀ : PTree e r₀)
    (start : ∀ a, R a 0 (r₀ a) (s₀ a)) (small : ∀ a i r s, i ≤ n a → R a i r s → r.size ≤ b a)
    (step : ∃ (r' : {p : Σ a, ℕ × Tree × σ a // p.2.1 < n p.1 ∧ R p.1 p.2.1 p.2.2.1 p.2.2.2} → Tree),
      PTree (fun p => .node (e p.1.1) (.node (enc p.1.2.1) p.1.2.2.1)) r' ∧
        ∀ p, ∃ s', R p.1.1 (p.1.2.1 + 1) (r' p) s' ∧ N p.1.1 p.1.2.1 p.1.2.2.2 s') :
    ∃ (r : α → ℕ → Tree) (s : ∀ a, ℕ → σ a), PTree (ext e fun a => Fin (n a + 1)) (fun p => r p.1 p.2) ∧
      ∀ a, s a 0 = s₀ a ∧ (∀ i ≤ n a, R a i (r a i) (s a i)) ∧ ∀ i < n a, N a i (s a i) (s a (i + 1)) := by
  classical
  obtain ⟨r', hr', next⟩ := step
  choose s' good rel using next
  let c (a) : ℕ → Tree × σ a := fun i => i.rec (r₀ a, s₀ a) fun i x =>
    if h : i < n a ∧ R a i x.1 x.2 then (r' ⟨⟨a, i, x⟩, h⟩, s' ⟨⟨a, i, x⟩, h⟩) else x
  have succ (a i) (h : i < n a ∧ R a i (c a i).1 (c a i).2) :
      c a (i + 1) = (r' ⟨⟨a, i, c a i⟩, h⟩, s' ⟨⟨a, i, c a i⟩, h⟩) := dite_eq_left h
  have inv (a) : ∀ i ≤ n a, R a i (c a i).1 (c a i).2 := by
    intro i hi
    induction i with
    | zero => exact start a
    | succ i ih =>
      rw [succ a i ⟨hi, ih (by omega)⟩]
      exact good ⟨⟨a, i, c a i⟩, hi, ih (by omega)⟩
  have link (a) (i) (hi : i < n a) : N a i (c a i).2 (c a (i + 1)).2 := by
    rw [succ a i ⟨hi, inv a i hi.le⟩]
    exact rel ⟨⟨a, i, c a i⟩, hi, inv a i hi.le⟩
  refine ⟨fun a i => (c a i).1, fun a i => (c a i).2, ?_, fun a => ⟨rfl, inv a, link a⟩⟩
  have top (p : Σ a, Fin (n a + 1)) : p.2.val ≤ n p.1 := Nat.le_of_lt_succ p.2.2
  refine PTime.trajectory (δ := fun _ _ => Tree) (σ := fun (p : Σ a, Fin (n a + 1)) i => (c p.1 i).1)
    (n := fun p => p.2.val) PTime.var (h₀.pull _ ptree_ext) (hb.pull _ ptree_ext)
    (fun p i hi => small _ i _ _ (hi.trans (top p)) (inv _ i (hi.trans (top p)))) ?_
  have lt (q : Σ p : Σ a, Fin (n a + 1), Fin p.2.val) : q.2.val < n q.1.1 := q.2.2.trans_le (top q.1)
  exact (hr'.pull
    (fun q : Σ p : Σ a, Fin (n a + 1), Fin p.2.val => ⟨⟨q.1.1, q.2, c q.1.1 q.2⟩, lt q, inv _ _ (lt q).le⟩)
    (PTree.self.fst.fst.fst.node (PTree.self.fst.snd.node PTree.self.snd))).congr fun q =>
      congrArg Prod.fst (succ _ _ ⟨lt q, inv _ _ (lt q).le⟩)

variable {σ : α → Type u}

/-- The type of properties of families of states, with parameters in `α`. -/
abbrev FamPred (σ : α → Type u) : Type (u + 1) :=
  ∀ ⦃α' : Type u⦄, (α' → Tree) → ∀ φ : α' → α, (∀ a, σ (φ a)) → Prop

/-- The property holds for a family exactly when small codes of the states of the family are computed. -/
def Codable (e : α → Tree) (U : FamPred σ) : Prop :=
  ∃ (R : ∀ a, σ a → Tree → Prop) (b : α → ℕ), PBound e b ∧ (∀ a s r, R a s r → r.size ≤ b a) ∧
    ∀ ⦃α' : Type u⦄ (e' : α' → Tree) (φ : α' → α) (s : ∀ a, σ (φ a)), (PTree e' fun a => e (φ a)) →
      (U e' φ s ↔ ∃ r, PTree e' r ∧ ∀ a, R (φ a) (s a) (r a))

namespace Codable
variable {U U' : FamPred σ} {b : α → ℕ}

theorem congr (h : Codable e U) (eq : ∀ ⦃α' : Type u⦄ (e' : α' → Tree) (φ : α' → α) (s : ∀ a, σ (φ a)),
    (PTree e' fun a => e (φ a)) → (U' e' φ s ↔ U e' φ s)) : Codable e U' :=
  let ⟨R, b, hb, small, iff⟩ := h
  ⟨R, b, hb, small, fun _ e' φ s hφ => (eq e' φ s hφ).trans (iff e' φ s hφ)⟩

theorem and (h : Codable e U) (h' : Codable e U') : Codable e fun _ e' φ s => U e' φ s ∧ U' e' φ s := by
  obtain ⟨R, b, hb, small, iff⟩ := h
  obtain ⟨R', b', hb', small', iff'⟩ := h'
  refine ⟨fun a s r => ∃ x y, r = .node x y ∧ R a s x ∧ R' a s y, fun a => b a + b' a + 1,
    (hb.add hb').add (.const 1), ?_, fun _ e' φ s hφ => ?_⟩
  · rintro a s _ ⟨x, y, rfl, hx, hy⟩
    exact Nat.succ_le_succ (Nat.add_le_add (small a s x hx) (small' a s y hy))
  · refine (and_congr (iff e' φ s hφ) (iff' e' φ s hφ)).trans
      ⟨fun ⟨⟨x, px, hx⟩, y, py, hy⟩ => ⟨_, px.node py, fun a => ⟨_, _, rfl, hx a, hy a⟩⟩, fun ⟨r, pr, hr⟩ =>
        ⟨⟨_, pr.fst, fun a => ?_⟩, _, pr.snd, fun a => ?_⟩⟩ <;>
      obtain ⟨x, y, e, hx, hy⟩ := hr a <;> rwa [e]

/-- A computed value whose code is small whenever a condition holds. -/
theorem small {β : ∀ a, σ a → Type} [∀ a s, Coded (β a s)] (f : ∀ a s, β a s) (p : ∀ a, σ a → Prop) (hb : PBound e b)
    (h : ∀ a s, p a s → (enc (f a s)).size ≤ b a) :
    Codable e fun _ e' φ s => (PTime e' fun a => f (φ a) (s a)) ∧ ∀ a, p (φ a) (s a) :=
  ⟨fun a s r => r = enc (f a s) ∧ p a s, b, hb, fun a s _ hr => hr.1 ▸ h a s hr.2, fun _ _ _ _ _ =>
    ⟨fun h => ⟨_, h.1, fun a => ⟨rfl, h.2 a⟩⟩, fun ⟨_, pr, hr⟩ => ⟨pr.congr fun a => (hr a).1.symm, fun a => (hr a).2⟩⟩⟩

theorem pointwise (p : ∀ a, σ a → Prop) : Codable e fun _ _ φ s => ∀ a, p (φ a) (s a) :=
  (small (fun _ _ => ()) p (.const 1) fun _ _ _ => le_rfl).congr fun _ _ _ _ _ => (and_iff_right (.const ())).symm

theorem nat (hb : PBound e b) (f : ∀ a, σ a → ℕ) :
    Codable e fun _ e' φ s => (PTime e' fun a => f (φ a) (s a)) ∧ ∀ a, f (φ a) (s a) ≤ b (φ a) :=
  small f (fun a s => f a s ≤ b a) hb.size_enc_nat fun a s h => by rw [size_enc_nat, size_enc_nat]; omega

/-- A value whose type is indexed by a small number. -/
theorem graded {β : α → ℕ → Type} [∀ a n, Coded (β a n)] (hβ : Bounded (ext e fun _ => ℕ) fun p => β p.1 p.2)
    (hb : PBound e b) (m : ∀ a, σ a → ℕ) (f : ∀ a s, β a (m a s)) :
    Codable e fun _ e' φ s => (PTime e' fun a => f (φ a) (s a)) ∧ ∀ a, m (φ a) (s a) ≤ b (φ a) :=
  let ⟨_, hc, h⟩ := hβ.uniform hb
  small f (fun a s => m a s ≤ b a) hc fun a _ le => h a _ le _

/-- A finite set with a bound on its number of elements. -/
theorem finset {β : α → Type} [∀ a, Coded (β a)] (hβ : Bounded e β) (hb : PBound e b) (f : ∀ a, σ a → Finset (β a)) :
    Codable e fun _ e' φ s => (PTime e' fun a => f (φ a) (s a)) ∧ ∀ a, (f (φ a) (s a)).card ≤ b (φ a) :=
  let ⟨c, hc, h⟩ := hβ
  small f (fun a s => (f a s).card ≤ b a) ((hb.mul (hc.add (.const 1))).add (.const 1)) fun a s le =>
    (size_enc_list_le fun x _ => h a x).trans (by rw [length_sorted]; gcongr)

/-- Existential quantification over a component of the state. -/
theorem «exists» {W : ∀ a, σ a → Type} {U : FamPred fun a => Σ s, W a s} (h : Codable e U) :
    Codable e fun _ e' φ s => ∃ w : ∀ a, W (φ a) (s a), U e' φ fun a => ⟨s a, w a⟩ := by
  obtain ⟨R, b, hb, small, iff⟩ := h
  refine ⟨fun a s r => ∃ w, R a ⟨s, w⟩ r, b, hb, fun a s r ⟨w, h⟩ => small a _ r h, fun _ e' φ s hφ => ?_⟩
  simp only [iff e' φ _ hφ]
  exact ⟨fun ⟨w, r, pr, h⟩ => ⟨r, pr, fun a => ⟨w a, h a⟩⟩,
    fun ⟨r, pr, h⟩ => ⟨fun a => (h a).choose, r, pr, fun a => (h a).choose_spec⟩⟩

/-- A property with one more variable, which ranges over a listed type. -/
theorem ext {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] (hι : Listed e ι)
    {U : FamPred fun p : Σ a, ι a => σ p.1} (h : Codable (Unif.ext e ι) U) :
    Codable e fun _ e' φ s => U (Unif.ext e' fun a => ι (φ a)) (fun p => ⟨φ p.1, p.2⟩) fun p => s p.1 := by
  obtain ⟨R, b, hb, small, iff⟩ := h
  obtain ⟨c, hc, le⟩ := Bounded.pi (δ := fun a i => {x : Tree // x.size ≤ b ⟨a, i⟩}) hι ⟨b, hb, fun _ x => x.2⟩
  refine ⟨fun a s r => ∃ t : ∀ i, {x : Tree // x.size ≤ b ⟨a, i⟩}, r = enc t ∧ ∀ i, R ⟨a, i⟩ s (t i), c, hc,
    fun a _ _ ⟨t, e, _⟩ => e ▸ le a t, fun _ e' φ s hφ => (iff _ _ _ (hφ.ext_map ι)).trans ⟨fun ⟨r, pr, hr⟩ => ?_, ?_⟩⟩
  · let t (a i) : {x : Tree // x.size ≤ b ⟨φ a, i⟩} := ⟨r ⟨a, i⟩, small _ _ _ (hr ⟨a, i⟩)⟩
    exact ⟨_, PTime.lam (f := t) (hι.pull φ hφ) pr, fun a => ⟨t a, rfl, fun i => hr ⟨a, i⟩⟩⟩
  · rintro ⟨r, pr, hr⟩
    choose t e ht using hr
    exact ⟨_, PTime.unlam (f := t) (pr.congr fun a => (e a).symm), fun p => ht p.1 p.2⟩

/-- Iteration of a step that is possible on every family with the property; the invariant at stage `i` is
`Inv a i`. -/
theorem iterate (h : Codable e U) {n : α → ℕ} (hn : PTime e n) {Inv : ∀ a, ℕ → σ a → Prop} {s₀ : ∀ a, σ a}
    (start : U e (fun a => a) s₀) (inv : ∀ a, Inv a 0 (s₀ a))
    (step : ∀ ⦃α' : Type u⦄ (e' : α' → Tree) (φ : α' → α) (i : α' → ℕ) (s : ∀ a, σ (φ a)),
      (PTree e' fun a => e (φ a)) → PTime e' i → U e' φ s → (∀ a, i a < n (φ a) ∧ Inv (φ a) (i a) (s a)) →
      ∃ s', U e' φ s' ∧ ∀ a, Inv (φ a) (i a + 1) (s' a)) :
    ∃ s, U e (fun a => a) s ∧ ∀ a, Inv a (n a) (s a) := by
  obtain ⟨R, b, hb, small, iff⟩ := h
  obtain ⟨r₀, p₀, h₀⟩ := (iff e _ s₀ .self).1 start
  obtain ⟨r, s, pr, hs⟩ := exists_realized_chain (e := e) (R := fun a i r s => R a s r ∧ Inv a i s)
    (N := fun _ _ _ _ => True) (n := n) hb p₀ (fun a => ⟨h₀ a, inv a⟩) (fun a _ r s _ h => small a s r h.1) (by
      let e' (p : {p : Σ a, ℕ × Tree × σ a // p.2.1 < n p.1 ∧ R p.1 p.2.2.2 p.2.2.1 ∧ Inv p.1 p.2.1 p.2.2.2}) : Tree :=
        .node (e p.1.1) (.node (enc p.1.2.1) p.1.2.2.1)
      have self : PTree e' e' := .self
      obtain ⟨s', hs', next⟩ := step e' (fun p => p.1.1) (fun p => p.1.2.1) (fun p => p.1.2.2.2) self.fst self.snd.fst
        ((iff e' _ _ self.fst).2 ⟨fun p => p.1.2.2.1, self.snd.snd, fun p => p.2.2.1⟩) fun p => ⟨p.2.1, p.2.2.2⟩
      obtain ⟨r', pr', hr'⟩ := (iff e' _ _ self.fst).1 hs'
      exact ⟨r', pr', fun p => ⟨s' p, ⟨hr' p, next p⟩, trivial⟩⟩)
  have last (a) := (hs a).2.1 (n a) le_rfl
  exact ⟨fun a => s a (n a), (iff e _ _ .self).2 ⟨_, pr.pull (fun a => ⟨a, Fin.last _⟩) (PTime.finLast hn).ptree_ext,
    fun a => (last a).1⟩, fun a => (last a).2⟩

end Codable

end Pke.Unif
