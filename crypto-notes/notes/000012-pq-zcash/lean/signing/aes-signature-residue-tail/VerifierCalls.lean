import ShownKeyOracle
/-! From a verifier's own calls to the win event of rom; fair encodings exist. -/
open Finset Polynomial
namespace AesProofSig
variable {Msg Out : Type} (ps : (M : Type) → ℕ → Msg → Option M) (rs : (C : Type) → ℕ → Option ((Out → C) ⊕ C))
/-- e parses messages and reads coins by round number and type only, so alike for all tables. -/
def Uses : ℕ → (p : Proto) → Enc Msg Out p → Prop
  | _, .done _, _ => True
  | i, @Proto.round M C _ next, e => e.1 = ps M i ∧ rs C i = some e.2.1 ∧ ∀ m c, Uses (i + 1) (next m c) (e.2.2 m c)
/-- The transcript is what the coin points, oldest first, parse to. -/
def Mt : ℕ → List (Any × Any) → List (Msg × Out) → Prop
  | _, [], ch => ch = []
  | _, _ :: _, [] => False
  | i, t :: tl, b :: ch => ps t.1.1 i b.1 = some t.1.2 ∧
      ((∃ f, rs t.2.1 i = some (.inl f) ∧ f b.2 = t.2.2 ∧ Mt (i + 1) tl ch) ∨
       (rs t.2.1 i = some (.inr t.2.2) ∧ Mt (i + 1) tl (b :: ch)))
theorem acc_flat {p tl} (h : Acc p tl) : ∀ i (e : Enc Msg Out p) ch, Uses ps rs i p e → Mt ps rs i tl ch →
    ∃ w : Prop, ch.foldl (fun p b => p.adv b.1 b.2) (flat p e) = .done w ∧ w := by
  induction h with
  | done w => intro i e ch _ m; obtain rfl : ch = [] := m; exact ⟨_, rfl, w⟩
  | @round M C _ next m c tl _ ih =>
    rintro i ⟨p, r, e⟩ (_ | ⟨b, ch⟩) ⟨u1, u2, u3⟩ mt
    · exact mt.elim
    obtain ⟨m1, m2⟩ := mt
    have m1 : p b.1 = some m := (congrFun u1 b.1).trans m1
    have s : (flat (.round M C next) (p, r, e)).adv b.1 b.2 =
      r.elim (fun f => flat (next m (f b.2)) (e m (f b.2))) fun c0 => (flat (next m c0) (e m c0)).adv b.1 b.2 := by
      show (p b.1).elim _ _ = _; rw [m1]; rfl
    rw [List.foldl_cons, s]
    rcases m2 with ⟨f, a, q, t⟩ | ⟨a, t⟩
    · obtain rfl : r = .inl f := Option.some.inj (u2.symm.trans a)
      have q : f b.2 = c := q
      have := ih _ _ _ (u3 m c) t
      rw [← q] at this; exact this
    · obtain rfl : r = .inr c := Option.some.inj (u2.symm.trans a)
      exact ih _ _ (b :: ch) (u3 _ _) t
/-- The same transcript with all test bits zero. -/
def grl : List ℕ → List (Any × Any) → List (Any × Any)
  | g :: gs, t :: tl => (t.1, ⟨Fin (2 ^ g) × t.2.1, (0, t.2.2)⟩) :: grl gs tl
  | _, tl => tl
lemma Acc.gr {p tl} (h : Acc p tl) : ∀ gs, Acc (p.gr gs) (grl gs tl) := by
  induction h with
  | done w => intro gs; cases gs <;> exact .done w
  | @round M C _ next m c tl a ih =>
    rintro (_ | ⟨g, gs⟩)
    · exact .round a
    · exact .round (m := m) (c := ((0 : Fin (2 ^ g)), c)) ((ih gs).cast (if_pos rfl).symm)

variable {S L P ι X Y Cj : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Cj] {n κ a m q η : ℕ}
/-- All coin sets have sizes dividing k. -/
def Dv (k : ℕ) : Proto → Prop
  | .done _ => True
  | @Proto.round _ C _ next => Fintype.card C ∣ k ∧ ∀ m c, Dv k (next m c)
lemma Dv.mono {k k'} (h : k ∣ k') : ∀ p, Dv k p → Dv k' p
  | .done _, _ => trivial
  | @Proto.round _ _ _ _, d => ⟨d.1.trans h, fun m c => Dv.mono h _ (d.2 m c)⟩
lemma Dv.gr {k b} : ∀ (p : Proto) (gs : List ℕ), (∀ g ∈ gs, g ≤ b) → Dv k p → Dv (2 ^ b * k) (p.gr gs)
  | .done _, gs, _, _ => by cases gs <;> trivial
  | @Proto.round _ _ _ _, [], _, d => Dv.mono (dvd_mul_left _ _) _ d
  | @Proto.round _ _ _ next, g :: gs, h, d => ⟨by
      rw [Fintype.card_prod, Fintype.card_fin]; exact mul_dvd_mul (pow_dvd_pow 2 (h g (by simp))) d.1, fun m c => by
      show Dv _ (if _ then _ else _)
      split_ifs
      exacts [Dv.gr _ gs (fun g e => h g (by simp [e])) (d.2 _ _), trivial]⟩
/-- For any parsers there are readers, constant on one-point coin sets, and, for each protocol whose coin set sizes all divide |Out|, a fair encoding that uses them. -/
theorem enc_ex [Fintype Out] [Nonempty Out] : ∃ rs, (∀ C i c0, (∀ c : C, c = c0) → rs C i = some (.inr c0)) ∧ ∀ (p : Proto) i, Dv (Fintype.card Out) p →
    ∃ e : Enc Msg Out p, Fair p e ∧ Uses ps rs i p e := by
  classical
  let ok := fun (C : Type) (f : Out → C) => ∀ (_ : Fintype C) (P : C → Prop), pr (fun o => P (f o)) ≤ pr P
  refine ⟨fun C _ => if u : ∃ c0 : C, ∀ c, c = c0 then some (.inr u.choose) else
    if h : ∃ f, ok C f then some (.inl h.choose) else none, fun C i c0 h =>
      (dif_pos ⟨c0, h⟩).trans (congrArg (some ∘ Sum.inr) (h _)), fun p => ?_⟩
  induction p with
  | done w => exact fun _ _ => ⟨(), trivial, trivial⟩
  | @round M C i0 next ih =>
    intro i d
    obtain ⟨f, hf⟩ := fair_reader d.1
    have h : ∃ f, ok C f := ⟨f, fun i1 P => by obtain rfl := Subsingleton.elim i0 i1; exact (hf P).le⟩
    choose e h1 h2 using fun m c => ih m c (i + 1) (d.2 m c)
    by_cases u : ∃ c0 : C, ∀ c, c = c0
    · exact ⟨(ps M i, .inr u.choose, e), ⟨u.choose_spec, h1⟩, rfl, dif_pos u, h2⟩
    · exact ⟨(ps M i, .inl h.choose, e), ⟨h.choose_spec i0, h1⟩, rfl, (dif_neg u).trans (dif_pos h), h2⟩
theorem Pub.dv_mid (pb : Pub S L P ι X Y n κ a m q) {k} (h3 : Fintype.card (L × (Cube a ⊕ X → L)) ∣ k) (fn)
    (hf : ∀ a ρ y, Dv k (fn a ρ y)) (τ) : Dv k (pb.mid fn τ) := by
  have hL : Fintype.card L ∣ k := by
    rw [Fintype.card_prod] at h3; exact (dvd_mul_right _ _).trans h3
  have z : ∀ (f : (Cube a → Form L ((Fin n ⊕ Y) × Cube κ)) → (Cube a → Form L ((Fin n ⊕ Y) × Cube κ)) → _ → L → _ → Proto),
      (∀ A B C s w, Dv k (f A B C s w)) → ∀ m τ A B C ζ s w, Dv k (zc f m τ A B C ζ s w) := fun f hf m => by
    induction m with
    | zero => intros; exact hf _ _ _ _ _
    | succ m ih => intros; exact ⟨hL, fun _ _ => ih _ _ _ _ _ _ _⟩
  have d : ∀ (f : ((Fin n ⊕ Y) × Cube κ → ℕ → L) → L → Proto), (∀ c y, Dv k (f c y)) → ∀ n ψ c y, Dv k (desc f n ψ c y) :=
    fun f hf n => by
      induction n with
      | zero => intros; exact hf _ _
      | succ n ih => intros; exact ⟨hL, fun _ _ => ih _ _ _⟩
  have c : ∀ κ (f : (Fin n ⊕ Y → L) → _ → L → Proto) a y, (∀ a ρ y, Dv k (f a ρ y)) → Dv k (cs κ f a y) := fun κ => by
    induction κ with
    | zero => intro f a y hf; exact hf _ _ _
    | succ κ ih => intro f a y hf; exact ⟨hL, fun _ _ => ih _ _ _ fun _ _ _ => hf _ _ _⟩
  refine ⟨hL, fun _ _ => z _ (fun _ _ _ _ _ => ?_) _ _ _ _ _ _ _ _⟩
  refine ⟨hL, fun _ _ => ⟨by simp, fun _ _ => d _ (fun _ _ => ?_) _ _ _ _⟩⟩
  refine ⟨h3, fun _ _ => d _ (fun _ _ => c _ _ _ _ fun _ _ _ => ?_) _ _ _ _⟩
  exact hf _ _ _
end AesProofSig
#print axioms AesProofSig.acc_flat
#print axioms AesProofSig.enc_ex
#print axioms AesProofSig.Pub.dv_mid
