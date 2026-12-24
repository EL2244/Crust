import BlockCiphers.SumsOfProducts.NormalForm.DeepForeheadStatement
import BlockCiphers.SumsOfProducts.NormalForm.SeenByMostPlayers
import BlockCiphers.SumsOfProducts.NormalForm.TeamsAndHashValues

/-! Each team of players splits its function into parts, and the parts with equal hash values are added together
(`exists_exchange_step`). After `n` rounds, a function indexed by an `n`-tuple of teams is a sum of gates, each seen
by most blocks of one of these teams, plus a function that the answers determine (`exists_exchange`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

section Teams
variable {α : Type u} {e : α → Unif.Tree} {p : α → ℕ} {d : ℕ} [∀ a, Fact (p a).Prime]

theorem listed_block (hp : PTime e p) (d : ℕ) : Listed e fun a => Block d (p a) :=
  (Listed.zmod hp).prod ((Listed.zmod hp).piConst _)

theorem listed_team (hp : PTime e p) (d : ℕ) : Listed e fun a => Team d (p a) :=
  ((Listed.zmod hp).piConst _).piConst _

@[ptime] theorem ptime_rsEval {c : ∀ a, Fin d → ZMod (p a)} {x : ∀ a, ZMod (p a)} (hp : PTime e p) (hc : PTime e c)
    (hx : PTime e x) : PTime e fun a => rsEval (c a) (x a) := by unfold rsEval; ptime

variable {g : ∀ a, Team d (p a)} {x : ∀ a, ZMod (p a)}

@[ptime] theorem ptime_block (hp : PTime e p) (hg : PTime e g) (hx : PTime e x) :
    PTime e fun a => (g a).block (x a) := by unfold Team.block; ptime

@[ptime] theorem ptime_hash (hp : PTime e p) (hg : PTime e g) (hx : PTime e x) :
    PTime e fun a => (g a).hash (x a) := by unfold Team.hash; ptime

theorem pdec_mem_collide {b : ∀ a, Block d (p a)} (hp : PTime e p) (hb : PTime e b) (hg : PTime e g)
    (hx : PTime e x) : PDec e fun a => b a ∈ (g a).collide (x a) := by
  simp only [Team.collide, Set.mem_ofPred_eq]
  ptime

end Teams

/-- A single level of the split step followed by the exchange step. -/
theorem exists_exchange_step {j : ℕ} (hj : USplitPieces.{u} j) (d A Δ D : ℕ) :
    ∃ A' D' p₀ : ℕ, ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (At W Ans : α → Type) [∀ a, Coded (At a)] [∀ a, Fintype (At a)]
    [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] (p m : α → ℕ)
    [∀ a, Fact (p a).Prime] (U : ∀ a, Block d (p a) → Submodule F2 ((At a → F2) → F2))
    (V : ∀ a, Submodule F2 ((At a → F2) → F2)) (ans : ∀ a, Ans a → (At a → F2) → F2),
    UWindow e Δ U V → Listed e W → Listed e Ans → PTime e p → PTime e m → (Budget e fun a => m a * p a) →
    (∀ a, p₀ ≤ p a ∧ 1 ≤ m a ∧ m a ≤ p a ^ A ∧ Fintype.card (W a) ≤ p a ^ A ∧ Fintype.card (At a) ≤ 2 ^ m a) →
    ∀ Γ : ∀ a, Team d (p a) → W a → (At a → F2) → F2,
    UXC D (j + 1) (ext e fun a => Team d (p a) × W a) (fun x => m x.1) (fun x => p x.1 ^ A) (fun x => ans x.1)
      (fun x => V x.1) (fun x => Γ x.1 x.2.1 x.2.2) →
    ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' j e (fun a => m a * p a) (fun a => p a ^ A') (fun a => p a ^ (d * d) * (m a * p a))
        (fun a (_ : Unit) => V a) ans q ∧
      ∃ Γ' : ∀ a, W a → Block d (p a) → (At a → F2) → F2,
        UXC D' (j + 1) (ext e fun a => W a × Block d (p a)) (fun x => m x.1 * p x.1) (fun x => p x.1 ^ A')
          (fun x => Sum.elim (ans x.1) (q x.1)) (fun x => V x.1) (fun x => Γ' x.1 x.2.1 x.2.2) ∧
        USeenByMost D' j d (ext e fun a => Team d (p a) × W a) (fun x => m x.1 * p x.1) (fun x => p x.1 ^ A')
          (fun x => Sum.elim (ans x.1) (q x.1)) (fun x => V x.1) (fun x y => U x.1 (x.2.1.block y))
          fun x => Γ x.1 x.2.1 x.2.2 + ∑ y, Γ' x.1 x.2.2 (y, x.2.1.hash y) := by
  classical
  obtain ⟨A', D', p₀, H⟩ := hj A (Δ * d) D
  refine ⟨d * d + A' + 1, D', max p₀ (Δ + 1),
    fun α e At W Ans _ _ _ _ _ _ p m _ U V ans hw hW hA hp hm bd hle Γ hΓ => ?_⟩
  have hp1 (a : α) : 1 ≤ p a := (Fact.out : (p a).Prime).one_le
  have hpow (a : α) {k l : ℕ} (h : k ≤ l) : p a ^ k ≤ p a ^ l := Nat.pow_le_pow_right (hp1 a) h
  have hA' (a : α) : p a ^ A' ≤ p a ^ (d * d + A' + 1) := hpow a (by omega)
  have hT := listed_team hp d
  -- what the super-players hold
  have hM := (hw.pull (fun x : Σ a, Team d (p a) => x.1) ptree_ext).superPlayers (K' := fun x => ZMod (p x.1))
    (fun x => by
      rw [Nat.card_eq_fintype_card, Block.card_eq]
      exact (le_of_max_le_right (hle _).1).trans (Nat.le_self_pow (Nat.succ_ne_zero d) _))
    (by ptime) (fun x => x.2.collide) (by ptime [pdec_mem_collide]) fun x => x.2.ncard_mem_collide_le
  -- the split step
  obtain ⟨New, _, _, q, hask, P, hP, hs⟩ := H _ (fun x => At x.1) (fun x => ZMod (p x.1)) (fun x => W x.1)
    (fun x => Ans x.1) (fun x => p x.1) (fun x => m x.1) _ _ (fun x => ans x.1) hM hW⟪Sigma.fst⟫ hA⟪Sigma.fst⟫
    hp.weaken hm.weaken bd⟪Sigma.fst⟫ (fun x => ⟨le_of_max_le_left (hle _).1, (ZMod.card _).ge, (hle _).2⟩)
    (fun x => Γ x.1 x.2) hΓ⟪fun y => ⟨y.1.1, y.1.2, y.2⟩⟫
  let q' (a : α) (x : Σ g, New ⟨a, g⟩) : (At a → F2) → F2 := q ⟨a, x.1⟩ x.2
  replace hP := hP.of_knows ((UKnows.sigma (w := ans) (q := q) hA hask.listed).pull _ ptree_ext)
  have hcard (a : α) (T : Finset (Team d (p a))) : T.card * p a ^ A' ≤ p a ^ (d * d + A') := by
    rw [pow_add, ← Team.card_eq]
    exact Nat.mul_le_mul_right _ T.card_le_univ
  -- the exchange step
  refine ⟨fun a => Σ g, New ⟨a, g⟩, inferInstance, inferInstance, q',
    (UAsks.sigma hA hT hask).mono le_rfl (fun _ => le_rfl) hA' fun a => by rw [Team.card_eq],
    fun a ω b => ∑ g with g.hash b.1 = b.2, P ⟨a, g⟩ ω b.1, ?_, ?_⟩
  · refine .mono (.sum (s := fun x => p x.1 ^ A') (by ptime) ?_) le_rfl
      (fun _ => le_rfl) (fun x => (hcard _ _).trans (hpow _ (by omega))) fun _ => le_rfl
    exact .mono hP⟪fun y => ⟨⟨y.1.1.1, y.1.2⟩, y.1.1.2.1, y.1.1.2.2.1⟩⟫ le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
      fun _ => inf_le_left
  · refine .congr ?_ fun x => (congrArg (· + _) (hs ⟨x.1, x.2.1⟩ x.2.2)).trans
      (sum_add_sum_fibre (M := (At x.1 → F2) → F2) Team.hash (fun g y => P ⟨x.1, g⟩ x.2.2 y) x.2.1)
    refine .sum (s := fun x => p x.1 ^ (d * d + A')) (by ptime) ?_ (fun x => by simp [pow_succ'])
      fun x => hpow _ (by omega)
    refine .sum (s := fun y => p y.1.1.1 ^ A') (by ptime) ?_ (fun _ => hcard _ _) fun _ => hpow _ (by omega)
    refine UXC.seenByMost hP⟪fun z => ⟨⟨z.1.1.1.1.1, z.1.2⟩, z.1.1.1.1.2.2, z.1.1.1.2⟩⟫
      (miss := fun z => {x | z.1.1.1.1.2.1.block x ∉ z.1.2.collide z.1.1.1.2}) (by ptime [pdec_mem_collide])
      (fun z => ?_) (fun _ => inf_le_left) fun z x hx => inf_le_right.trans (iInf₂_le _ (by simpa using hx))
    obtain ⟨hne, hg⟩ := Finset.mem_erase.1 z.2
    simpa [← Set.ncard_coe_finset] using Team.ncard_not_mem_collide_le hne (Finset.mem_filter.1 hg).2

/-- The split and exchange steps, carried out over `n` levels. -/
theorem exists_exchange {j : ℕ} (hj : USplitPieces.{u} j) (d n A Δ D : ℕ) :
    ∃ A' D' p₀ : ℕ, ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (At ι Ans : α → Type) [∀ a, Coded (At a)] [∀ a, Fintype (At a)]
    [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)] (p m : α → ℕ)
    [∀ a, Fact (p a).Prime] (U : Fin n → ∀ a, Block d (p a) → Submodule F2 ((At a → F2) → F2))
    (V : ∀ a, Submodule F2 ((At a → F2) → F2)) (ans : ∀ a, Ans a → (At a → F2) → F2),
    (∀ i, UWindow e Δ (U i) V) → Listed e ι → Listed e Ans → PTime e p → PTime e m →
    (Budget e fun a => m a * p a ^ ((d + 1) * n)) →
    (∀ a, p₀ ≤ p a ∧ 1 ≤ m a ∧ m a ≤ p a ^ A ∧ Fintype.card (ι a) ≤ m a ∧ Fintype.card (At a) ≤ 2 ^ m a) →
    ∀ Γ : ∀ a, (Fin n → Team d (p a)) → ι a → (At a → F2) → F2,
    UXC D (j + 1) (ext e fun a => (Fin n → Team d (p a)) × ι a) (fun x => m x.1) (fun x => p x.1 ^ A)
      (fun x => ans x.1) (fun x => V x.1) (fun x => Γ x.1 x.2.1 x.2.2) →
    ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' (j + 1) e (fun a => m a * p a ^ ((d + 1) * n)) (fun a => p a ^ A')
        (fun a => m a * p a ^ ((d + 1) * n + d * d + n + 1)) (fun a (_ : Unit) => V a) ans q ∧
      ∃ u : Fin n → ∀ a, (Fin n → Team d (p a)) → ι a → (At a → F2) → F2,
        (∀ i, USeenByMost D' j d (ext e fun a => (Fin n → Team d (p a)) × ι a)
          (fun x => m x.1 * p x.1 ^ ((d + 1) * n)) (fun x => p x.1 ^ A') (fun x => Sum.elim (ans x.1) (q x.1))
          (fun x => V x.1) (fun x y => U i x.1 ((x.2.1 i).block y)) fun x => u i x.1 x.2.1 x.2.2) ∧
        UDet (ext e fun a => (Fin n → Team d (p a)) × ι a) (fun x => Sum.elim (ans x.1) (q x.1))
          fun x => Γ x.1 x.2.1 x.2.2 + ∑ i, u i x.1 x.2.1 x.2.2 := by
  induction n generalizing A D with
  | zero =>
    refine ⟨A, D, 0, fun α e At ι Ans _ _ _ _ _ _ p m _ U V ans _ hι hA hp hm _ hle Γ hΓ =>
      ⟨ι, inferInstance, inferInstance, fun a => Γ a 0, ?_, fun i => i.elim0, fun i => i.elim0, ?_⟩⟩
    · refine .batch hA hι (fun a => (hle a).2.2.2.1.trans ?_) (win := fun _ _ => ()) (.const _)
        (.mono hΓ⟪fun x => ⟨x.1, 0, x.2⟩⟫ le_rfl (fun _ => by simp) (fun _ => le_rfl) fun _ => le_rfl)
      exact Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : (p a).Prime).pos _)
    · refine (UDet.entry (i := fun x => .inr x.2.2) (by ptime)).congr fun x => ?_
      rw [Subsingleton.elim x.2.1 0, Fin.sum_univ_zero, add_zero, Sum.elim_inr]
  | succ n ih =>
    obtain ⟨A₁, D₁, p₁, H₁⟩ := exists_exchange_step hj d (d * d * n + A) Δ D
    obtain ⟨A₂, D₂, p₂, H₂⟩ := ih (A + (d + 1) + A₁) D₁
    refine ⟨A₁ + A₂ + 1, max D₁ D₂, max p₁ p₂,
      fun α e At ι Ans _ _ _ _ _ _ p m _ U V ans hw hι hA hp hm bd hle Γ hΓ => ?_⟩
    have hp2 (a : α) : 2 ≤ p a := (Fact.out : (p a).Prime).two_le
    have hp0 (a : α) : 0 < p a := two_pos.trans_le (hp2 a)
    have hpow (a : α) {k l : ℕ} (h : k ≤ l) : p a ^ k ≤ p a ^ l := Nat.pow_le_pow_right (hp0 a) h
    have hm₁ (a : α) : m a * p a ≤ m a * p a ^ (d + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero d) _)
    have hfan (a : α) : m a * p a ^ (d + 1) * p a ^ ((d + 1) * n) = m a * p a ^ ((d + 1) * (n + 1)) := by ring
    have hm₂ (a : α) : m a * p a ≤ m a * p a ^ ((d + 1) * (n + 1)) :=
      (hm₁ a).trans (Nat.mul_le_mul_left _ (hpow a (Nat.le_mul_of_pos_right _ n.succ_pos)))
    have hA₁ (a : α) : p a ^ A₁ ≤ p a ^ (A₁ + A₂ + 1) := hpow a (by omega)
    have hA₂ (a : α) : p a ^ A₂ ≤ p a ^ (A₁ + A₂ + 1) := hpow a (by omega)
    have hpos (a : α) (k : ℕ) : 1 ≤ m a * p a ^ k := Nat.mul_pos (hle a).2.1 (pow_pos (hp0 a) k)
    have hT := (listed_team hp d).piConst (Fin n)
    obtain ⟨New₁, _, _, q₁, hask₁, Γ', hΓ', hsee⟩ := H₁ e At (fun a => (Fin n → Team d (p a)) × ι a) Ans p m (U 0) V
      ans (hw 0) (hT.prod hι) hA hp hm (bd.mono hm₂)
      (fun a => ⟨le_of_max_le_left (hle a).1, (hle a).2.1, (hle a).2.2.1.trans (hpow a (by omega)), by
        rw [Fintype.card_prod, Fintype.card_fun, Team.card_eq, Fintype.card_fin, ← pow_mul, pow_add]
        exact Nat.mul_le_mul_left _ ((hle a).2.2.2.1.trans (hle a).2.2.1), (hle a).2.2.2.2⟩)
      (fun a g ω => Γ a (Fin.cons g ω.1) ω.2) (.mono hΓ⟪fun x => ⟨x.1, Fin.cons x.2.1 x.2.2.1, x.2.2.2⟩⟫ le_rfl
        (fun _ => le_rfl) (fun x => hpow _ (by omega)) fun _ => le_rfl)
    obtain ⟨New₂, _, _, q₂, hask₂, u, hu, hdet⟩ := H₂ e At (fun a => ι a × Block d (p a)) (fun a => Ans a ⊕ New₁ a) p
      (fun a => m a * p a ^ (d + 1)) (fun i => U i.succ) V (fun a => Sum.elim (ans a) (q₁ a)) (fun i => hw i.succ)
      (hι.prod (listed_block hp d)) (hA.sum hask₁.listed) hp (by ptime) (bd.mono fun a => (hfan a).le)
      (fun a => ⟨le_of_max_le_right (hle a).1, hpos a _,
        (Nat.mul_le_mul_right _ (hle a).2.2.1).trans (by rw [← pow_add]; exact hpow a (by omega)),
        by rw [Fintype.card_prod, Block.card_eq]; exact Nat.mul_le_mul_right _ (hle a).2.2.2.1,
        (hle a).2.2.2.2.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (pow_pos (hp0 a) _)))⟩)
      (fun a ω x => Γ' a (ω, x.1) x.2) (.mono hΓ'⟪fun x => ⟨x.1, (x.2.1, x.2.2.1), x.2.2.2⟩⟫ le_rfl
        (fun _ => hm₁ _) (fun x => hpow _ (by omega)) fun _ => le_rfl)
    have hk := UKnows.assoc (w := ans) (w' := q₁) (w'' := q₂) hA hask₁.listed hask₂.listed
    refine ⟨fun a => New₁ a ⊕ New₂ a, inferInstance, inferInstance, fun a => Sum.elim (q₁ a) (q₂ a), ?_,
      Fin.cases (fun a ω i => Γ a ω i + ∑ y, Γ' a (Fin.tail ω, i) (y, (ω 0).hash y))
        fun l a ω i => ∑ y, u l a (Fin.tail ω) (i, y, (ω 0).hash y), fun l => ?_, ?_⟩
    · exact (((hask₁.mono (le_max_left _ D₂) hm₂ hA₁ fun _ => le_rfl).mono_level (hpos · _)
        (fun a => pow_pos (hp0 a) _) j.le_succ).trans hA (hask₂.mono (le_max_right _ _) (fun a => (hfan a).le) hA₂
          fun _ => le_rfl)).mono_count fun a => exchange_count (hp2 a) ..
    · refine Fin.cases ?_ (fun l => ?_) l
      · refine .mono (.of_knows (.congr hsee⟪fun x => ⟨x.1, x.2.1 0, Fin.tail x.2.1, x.2.2⟩⟫ fun x => ?_)
          ((hk.trans (.inl (hA.sum hask₁.listed))).pull _ ptree_ext)) (le_max_left _ _) (fun _ => hm₂ _)
          (fun _ => hA₁ _) fun _ _ => le_rfl
        simp only [Fin.cases_zero, Fin.cons_self_tail]
      · refine .sum (s := fun x => p x.1 ^ A₂) (by ptime) ?_
          (fun x => by rw [Finset.card_univ, ZMod.card, ← pow_succ']; exact hpow _ (by omega)) fun _ => hA₂ _
        exact .mono (.of_knows
          (hu l)⟪fun y => ⟨y.1.1.1, Fin.tail y.1.1.2.1, y.1.1.2.2, y.1.2, (y.1.1.2.1 0).hash y.1.2⟩⟫
          hk⟪fun y => y.1.1.1⟫) (le_max_right _ _) (fun _ => (hfan _).le) (fun _ => le_rfl) fun _ _ => le_rfl
    · refine .congr (.of_knows (.sum (T := fun _ => Finset.univ) (f := fun x (y : ZMod (p x.1)) =>
        let i := (x.2.2, y, (x.2.1 0).hash y)
        Γ' x.1 (Fin.tail x.2.1, i.1) i.2 + ∑ l, u l x.1 (Fin.tail x.2.1) i) (by ptime)
        hdet⟪fun y => ⟨y.1.1, Fin.tail y.1.2.1, y.1.2.2, y.2, (y.1.2.1 0).hash y.2⟩⟫) (hk.pull _ ptree_ext)) fun x => ?_
      simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
      rw [← add_assoc, ← add_assoc, ZModModule.add_self, zero_add, Finset.sum_comm, ← Finset.sum_add_distrib]

end Pke.UNormalForm
