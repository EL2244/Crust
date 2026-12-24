import Shared.Complexity.PolyTime.Calculus.Strings

/-! Numberings of listed types, embeddings into larger listed types, and names given by bit strings. -/

noncomputable section

namespace Complexity

universe u

variable {α : Type u} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

/-- A numbering of a listed type that is compatible with a computed rank. -/
theorem Listed.exists_equivFin_rank [∀ a, Fintype (ι a)] (h : Listed e ι) {rk : ∀ a, ι a → ℕ}
    (hrk : PTime (ext e ι) fun p => rk p.1 p.2) :
    ∃ φ : ∀ a, ι a ≃ Fin (Fintype.card (ι a)), (PTime e fun a i => φ a i) ∧ (PTime e fun a j => (φ a).symm j) ∧
      ∀ a i j, rk a i < rk a j → φ a i < φ a j := by
  classical
  have inj (a) : Function.Injective fun i : ι a => toLex (rk a i, enc i) := fun _ _ h =>
    enc_injective (congrArg (fun p => (ofLex p).2) h)
  choose φ val mono using fun a => exists_equivFin_key (inj a)
  have table : PTime e rk := .lam h hrk
  have count : PTime (ext e ι) fun p => (Finset.univ.filter fun j =>
      rk p.1 j < rk p.1 p.2 ∨ rk p.1 j = rk p.1 p.2 ∧ ¬enc p.2 ≤ enc j).card := by ptime [PDec.enc_le]
  have hφ : PTime e fun a i => φ a i :=
    .lam h (count.congr (β := fun _ => ℕ) fun p => by simp only [val, Prod.Lex.toLex_lt_toLex, not_le])
  exact ⟨φ, hφ, hφ.equiv_symm (by ptime), fun a i j lt => mono a i j (Prod.Lex.toLex_lt_toLex.2 (.inl lt))⟩

/-- A listed type has a numbering that is computed in both directions. -/
theorem Listed.exists_equivFin [∀ a, Fintype (ι a)] (h : Listed e ι) :
    ∃ φ : ∀ a, ι a ≃ Fin (Fintype.card (ι a)), (PTime e fun a i => φ a i) ∧ PTime e fun a j => (φ a).symm j :=
  let ⟨φ, hφ, hφ', _⟩ := h.exists_equivFin_rank (rk := fun _ _ => 0) (.const 0)
  ⟨φ, hφ, hφ'⟩

/-- A listed type has a computed injection into any listed type with at least as many elements. -/
theorem Listed.exists_embedding [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (h : Listed e ι) (h' : Listed e κ)
    (le : ∀ a, Nat.card (ι a) ≤ Nat.card (κ a)) : ∃ φ : ∀ a, ι a ↪ κ a, PTime e fun a i => φ a i := by
  have := fun a => Fintype.ofFinite (ι a)
  have := fun a => Fintype.ofFinite (κ a)
  simp only [Nat.card_eq_fintype_card] at le
  obtain ⟨φ, hφ, -⟩ := h.exists_equivFin
  obtain ⟨ψ, -, hψ⟩ := h'.exists_equivFin
  refine ⟨fun a => ⟨fun i => (ψ a).symm (Fin.castLE (le a) (φ a i)),
    (ψ a).symm.injective.comp ((Fin.castLE_injective _).comp (φ a).injective)⟩, ?_⟩
  exact .lam h (.app (fun p : Σ a, ι a => fun j => (ψ p.1).symm j) _ (by ptime) hφ.unlam.finCastLE)

/-- Two listed types of equal cardinality are related by a computed bijection. -/
theorem Listed.exists_equiv [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (h : Listed e ι) (h' : Listed e κ)
    (eq : ∀ a, Nat.card (ι a) = Nat.card (κ a)) : ∃ φ : ∀ a, ι a ≃ κ a, PTime e fun a i => φ a i :=
  let ⟨φ, hφ⟩ := h.exists_embedding h' fun a => (eq a).le
  ⟨fun a => .ofBijective (φ a) ((Nat.bijective_iff_injective_and_card _).2 ⟨(φ a).injective, eq a⟩), hφ⟩

/-- The numbers below `N a` are split into a computed set and its complement, each with its own numbering. -/
theorem PTime.exists_splitting {N n : α → ℕ} {Z : ∀ a, Finset (Fin (N a))} (h : PTime e Z) (hN : PTime e N)
    (hn : PTime e n) (size : ∀ a, (Z a).card = n a) :
    ∃ σ : ∀ a, Fin (N a) ≃ Fin (n a) ⊕ Fin (N a - n a), (PTime e fun a x => σ a x) ∧
      ∀ a i, (σ a).symm (.inl i) ∈ Z a := by
  obtain ⟨φ, hφ⟩ := (Listed.fin hn).exists_equiv (.coeFinset h) (by simp [size])
  obtain ⟨ψ, hψ⟩ := (Listed.fin (hN.subNat hn)).exists_equiv (κ := fun a => {x // x ∉ Z a}) (by ptime) (by simp [size])
  refine ⟨fun a => (((φ a).sumCongr (ψ a)).trans (.sumCompl (· ∈ Z a))).symm, .equiv_symm (.fin hN) ?_,
    fun a i => (φ a i).2⟩
  have left := hφ.unlam
  have right := hψ.unlam
  have table : PTime e fun a => Sum.elim (fun i => (φ a i).1) fun j => (ψ a j).1 := by ptime
  exact table.congr fun a => funext fun s => by cases s <;> rfl

/-- A computed map between listed types, injective for each parameter at which the target has at least as many
elements as the source. -/
theorem Listed.exists_injective_of_le [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (h : Listed e ι)
    (h' : Listed e κ) {k : ∀ a, κ a} (hk : PTime e k) :
    ∃ φ : ∀ a, ι a → κ a, PTime e φ ∧ ∀ a, Nat.card (ι a) ≤ Nat.card (κ a) → Function.Injective (φ a) := by
  let c (a : α) : Prop := Nat.card (ι a) ≤ Nat.card (κ a)
  obtain ⟨φ, hφ⟩ := (h.pull _ (ptree_sub (c := c))).exists_embedding (h'.pull _ ptree_sub) fun a => a.2
  refine ⟨fun a => if le : c a then φ ⟨a, le⟩ else fun _ => k a,
    .dite (.leNat (.natCard h) (.natCard h')) hφ (PTime.lam (f := fun a _ => k a) h hk.weaken).restrict, fun a le => ?_⟩
  simpa only [c, dite_eq_left le] using (φ ⟨a, le⟩).injective

/-- A nonempty listed type is a computed retract of any listed type with at least as many elements. -/
theorem Listed.exists_retraction [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] [∀ a, Nonempty (ι a)] (h : Listed e ι)
    (h' : Listed e κ) (le : ∀ a, Nat.card (ι a) ≤ Nat.card (κ a)) :
    ∃ (σ : ∀ a, ι a → κ a) (π : ∀ a, κ a → ι a), PTime e σ ∧ PTime e π ∧ ∀ a i, π a (σ a i) = i := by
  obtain ⟨σ, hσ⟩ := h.exists_embedding h' le
  obtain ⟨o, ho, eq⟩ := hσ.exists_preimage fun a => (σ a).injective
  obtain ⟨i₀, hi₀, -⟩ := PDec.exists_ptime (p := fun _ _ => True) h (.const _) fun _ => ⟨Classical.arbitrary _, trivial⟩
  exact ⟨fun a => σ a, fun a k => (o a k).elim (i₀ a) id, hσ, .lam h' (ho.optionElim hi₀.weaken .var),
    fun a i => (eq a _ id fun _ => i₀ a).symm.trans ((σ a).injective.extend_apply ..)⟩

/-- Inside a decided set of at least `k n` elements there are `k` disjoint decided subsets, each of size `n`. -/
theorem PDec.exists_disjoint_subsets [∀ a, Finite (ι a)] {B : ∀ a, Set (ι a)} {k n : α → ℕ} (hK : Listed e ι)
    (hk : PTime e k) (hn : PTime e n) (hB : PDec (ext e ι) fun p => p.2 ∈ B p.1)
    (h : ∀ a, k a * n a ≤ (B a).ncard) :
    ∃ C : ∀ a, Fin (k a) → Set (ι a),
      PDec (ext (ext e fun a => Fin (k a)) fun p => ι p.1) (fun p => p.2 ∈ C p.1.1 p.1.2) ∧
      ∀ a, (Pairwise fun i j => Disjoint (C a i) (C a j)) ∧ (∀ i, C a i ⊆ B a) ∧ ∀ i, n a ≤ (C a i).ncard := by
  obtain ⟨φ, hφ⟩ := ((Listed.fin hk).prod (.fin hn)).exists_embedding (κ := fun a => B a) (hK.subtype hB)
    fun a => by simpa using h a
  refine ⟨_, ?_, fun a => disjoint_rows (φ a)⟩
  have table := hφ.unlam
  simp only [Set.mem_ofPred_eq]
  ptime

/-- A computed encoding of a listed type by binary words, injective as soon as the word length suffices; no
listing of the space of words is required. -/
theorem Listed.exists_code_of_le [∀ a, Finite (ι a)] {k : α → ℕ} (h : Listed e ι) (hk : PTime e k) :
    ∃ φ : ∀ a, ι a → Fin (k a) → F2, PTime e φ ∧ ∀ a, Nat.card (ι a) ≤ 2 ^ k a → Function.Injective (φ a) := by
  have := fun a => Fintype.ofFinite (ι a)
  simp only [Nat.card_eq_fintype_card]
  obtain ⟨φ, hφ, -⟩ := h.exists_equivFin
  have num := hφ.unlam
  exact ⟨fun a i => bin (k a) (φ a i), by ptime, fun a le i i' eq =>
    (φ a).injective (Fin.ext (bin_injOn ((φ a i).2.trans_le le) ((φ a i').2.trans_le le) eq))⟩

theorem Listed.exists_code [∀ a, Finite (ι a)] {k : α → ℕ} (h : Listed e ι) (hk : PTime e k)
    (le : ∀ a, Nat.card (ι a) ≤ 2 ^ k a) :
    ∃ φ : ∀ a, ι a → Fin (k a) → F2, PTime e φ ∧ ∀ a, Function.Injective (φ a) :=
  (h.exists_code_of_le hk).imp fun _ => .imp_right fun inj a => inj a (le a)

/-! ## Names: each element receives one, and some names stay unused -/

variable [∀ a, Finite (ι a)]

/-- A computed injection names each element by its image. -/
theorem PTime.exists_numbering {c : ∀ a, ι a → κ a} (hc : PTime e c) (inj : ∀ a, Function.Injective (c a)) :
    ∃ o : ∀ a, κ a → Option (ι a), PTime (ext e κ) (fun p => o p.1 p.2) ∧ ∀ a, IsNumbering (o a) := by
  obtain ⟨o, ho, eq⟩ := hc.exists_preimage inj
  have same (a k) : o a k = Function.extend (c a) Option.some (fun _ => Option.none) k := by
    rw [eq]
    cases o a k <;> rfl
  refine ⟨o, ho, fun a i => ⟨c a i, (same ..).trans ((inj a).extend_apply ..), fun k hk => ?_⟩⟩
  have := eq a k (c a) id
  rw [hk] at this
  refine Eq.trans ?_ this
  by_cases mem : ∃ j, c a j = k
  · obtain ⟨j, rfl⟩ := mem
    exact ((inj a).extend_apply ..).symm
  · exact (Function.extend_apply' _ id _ mem).symm

/-- The bit strings of length `k` number any listed type with at most `2 ^ k` elements. -/
theorem Listed.exists_numbering {k : α → ℕ} (h : Listed e ι) (hk : PTime e k) (le : ∀ a, Nat.card (ι a) ≤ 2 ^ k a) :
    ∃ o : ∀ a, (Fin (k a) → F2) → Option (ι a),
      PTime (ext e fun a => Fin (k a) → F2) (fun p => o p.1 p.2) ∧ ∀ a, IsNumbering (o a) :=
  let ⟨_, hc, inj⟩ := h.exists_code hk le
  hc.exists_numbering inj

/-- The numbers below `k` number any listed type with at most `k` elements. -/
theorem Listed.exists_numbering_fin {k : α → ℕ} (h : Listed e ι) (hk : PTime e k) (le : ∀ a, Nat.card (ι a) ≤ k a) :
    ∃ o : ∀ a, Fin (k a) → Option (ι a),
      PTime (ext e fun a => Fin (k a)) (fun p => o p.1 p.2) ∧ ∀ a, IsNumbering (o a) :=
  let ⟨c, hc⟩ := h.exists_embedding (.fin hk) fun a => (le a).trans_eq (Nat.card_fin _).symm
  hc.exists_numbering fun a => (c a).injective

end Complexity
