import BlockCiphers.SumsOfProducts.NormalForm.ComputingRefereeNode

/-! A tree of referee games splits every function of a team's tuple into a function of one common tuple plus
functions of tuples seen by single players, with all tuples computable in polynomial time (`exists_node`). With `l`
levels of such trees, one common tuple serves all tuples indexed by sequences of `l` teams (`exists_levels`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- The length of the words produced at a node is bounded by `lam * F`. -/
private theorem node_length_le {k τ X F lam L : ℕ} (hk : 1 ≤ k) (hτ : 1 ≤ τ) (hF : 4 * k * τ * X ≤ F)
    (hL : L ≤ lam * τ) : (lam + L + (k * (lam * τ) + k * lam)) * X ≤ lam * F := by
  have h₁ : lam * τ ≤ k * (lam * τ) := Nat.le_mul_of_pos_left _ hk
  have h₂ : lam ≤ lam * τ := Nat.le_mul_of_pos_right _ hτ
  have h₃ : k * lam ≤ k * (lam * τ) := Nat.mul_le_mul_left k h₂
  calc _ ≤ 4 * (k * (lam * τ)) * X := Nat.mul_le_mul_right X (by omega)
    _ = lam * (4 * k * τ * X) := by ring
    _ ≤ lam * F := Nat.mul_le_mul_left lam hF

/-- The total length of the words of a node and those of its `k` subtrees. -/
private theorem tree_length_le {k F : ℕ} (hk : 1 ≤ k) (hF : 1 ≤ F) (lam δ : ℕ) :
    lam * F + k * (lam * F * (2 * k * F) ^ δ) ≤ lam * (2 * k * F) ^ (δ + 1) := by
  have h₁ : lam * (2 * k * F) ^ (δ + 1) = 2 * (k * (lam * F * (2 * k * F) ^ δ)) := by ring
  have h₂ : lam * F ≤ k * (lam * F * (2 * k * F) ^ δ) :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ hk)
  omega

/-- The total length of the words of one level and those of the higher levels. -/
private theorem levels_length_le {G : ℕ} (hG : 2 ≤ G) (lam δ c : ℕ) :
    lam * G ^ δ + lam * G ^ δ * G ^ c ≤ lam * G ^ (δ + c + 1) := by
  have h : lam * G ^ δ ≤ lam * G ^ δ * G ^ c := Nat.le_mul_of_pos_right _ (by positivity)
  calc _ ≤ lam * G ^ δ * G ^ c * 2 := by omega
    _ ≤ lam * G ^ δ * G ^ c * G := Nat.mul_le_mul_left _ hG
    _ = _ := by ring

/-- A node of height `δ`, where `B j` are the players of team `j` below the node and `Y j` is its word. -/
theorem exists_node (Δ N δ : ℕ) : ∀ (d D : ℕ) ⦃α : Type u⦄ (e : α → Unif.Tree) ⦃Ω K J X : α → Type⦄
    [∀ a, Coded (Ω a)] [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Coded (J a)] [∀ a, Finite (J a)]
    [∀ a, Coded (X a)] [∀ a, Fintype (X a)] ⦃U : ∀ a, K a → Submodule F2 (Ω a → F2)⦄
    ⦃V : ∀ a, Submodule F2 (Ω a → F2)⦄ ⦃team B : ∀ a, J a → Set (K a)⦄ ⦃c : ∀ a, J a → X a → F2⦄ ⦃k τ M F lam : α → ℕ⦄
    ⦃Y : ∀ a, J a → Set (Ω a → F2)⦄, D < 2 ^ δ → 3 ^ δ * d * Δ ≤ N →
    Teams e U V team c N → Referees e X k τ M F → PTime e lam →
    PDec (ext (ext e J) fun p => K p.1) (fun p => p.2 ∈ B p.1.1 p.1.2) →
    UWord (ext e J) (fun p => lam p.1) (fun p => Y p.1 p.2) →
    (∀ a, 1 ≤ lam a ∧ lam a * (2 * k a * F a) ^ δ ≤ M a ∧ ∀ j, B a j ⊆ team a j ∧ k a ^ δ ≤ (B a j).ncard ∧
      Y a j ⊆ Missed (U a) (V a) Δ d (B a j) D) →
    ∃ (Ψ : ∀ a, Set (Ω a → F2)) (Y' : ∀ a, J a → K a → Set (Ω a → F2)),
      UWord e (fun a => lam a * (2 * k a * F a) ^ δ) Ψ ∧
      UWord (ext (ext e J) fun p => K p.1) (fun p => lam p.1.1 * (2 * k p.1.1 * F p.1.1) ^ δ)
        (fun p => Y' p.1.1 p.1.2 p.2) ∧
      ∀ a, Ψ a ⊆ Missed (U a) (V a) Δ (3 ^ δ * d) ∅ 0 ∧ (∀ j v, Y' a j v ⊆ NormalForm.Poly (3 ^ δ * d) (U a v)) ∧
        ∀ j, SplitsAdd (Ψ a) (Y a j) (Y' a j) := by
  induction δ with
  | zero =>
    -- at a leaf the word is seen by any player below the node
    intro d D α e Ω K J X _ _ _ _ _ _ _ U V team B c k τ M F lam Y hD _ hT _ _ eB eY h
    obtain rfl : D = 0 := by simpa using hD
    obtain ⟨v, ev, hv⟩ := PDec.exists_ptime (p := fun (p : Σ a, J a) v => v ∈ B p.1 p.2)
      (hT.players.pull _ ptree_ext) eB fun p => Set.nonempty_of_ncard_ne_zero (s := B p.1 p.2) <| by
        have := ((h p.1).2.2 p.2).2.1
        rw [pow_zero] at this
        omega
    refine ⟨fun _ => ∅, fun a j v' => {g ∈ Y a j | v' = v ⟨a, j⟩}, .empty,
      ((eY.pull _ ptree_ext).sep (by ptime)).mono fun _ => by simp, fun a => ⟨by simp, fun j v' => ?_,
      fun j => .of_subset_player (v := v ⟨a, j⟩) fun g hg => ⟨hg, rfl⟩⟩⟩
    rintro g ⟨hg, rfl⟩
    simpa using Missed.le_poly_player (hv ⟨a, j⟩) (((h a).2.2 j).2.2 hg)
  | succ δ ih =>
    intro d D α e Ω K J X _ _ _ _ _ _ _ U V team B c k τ M F lam Y hD hN hT hR hlam eB eY h
    have hk := hR.ptime_k
    have hτ := hR.ptime_τ
    have hF := hR.ptime_F
    have hF₁ (a) : 1 ≤ F a := by
      obtain ⟨_, _, _⟩ := hR.one_le a
      exact lt_of_lt_of_le (by positivity) (hR.le a)
    have hsize (a) := tree_length_le (hR.one_le a).1 (hF₁ a) (lam a) δ
    have hsub (a) : lam a * F a * (2 * k a * F a) ^ δ ≤ k a * (lam a * F a * (2 * k a * F a) ^ δ) :=
      Nat.le_mul_of_pos_left _ (hR.one_le a).1
    have hdeg : 3 ^ δ * (3 * d) = 3 ^ (δ + 1) * d := by ring
    have hdeg' : 3 * d ≤ 3 ^ (δ + 1) * d := hdeg ▸ Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨L, hL, hLτ, R, R', eR, eR', href⟩ : HasReferees e k τ lam := hR.referees.pull (fun a => ⟨a, lam a, (h a).1,
      ((Nat.le_mul_of_pos_right _ (hF₁ a)).trans (Nat.le_of_add_right_le (hsize a))).trans (h a).2.1⟩)
      (PTree.self.node hlam)
    obtain ⟨C, eC, hC⟩ := PDec.exists_disjoint_subsets (e := ext e J) (k := fun p => k p.1) (n := fun p => k p.1 ^ δ)
      (B := fun p => B p.1 p.2) (hT.players.pull _ ptree_ext) (by ptime) (by ptime) eB
      fun p => by simpa [pow_succ'] using ((h p.1).2.2 p.2).2.1
    obtain ⟨y, ey, hy⟩ := eY.exists_enum hlam.weaken
    obtain ⟨Ψ₀, Y₀, eΨ₀, eY₀, h₀⟩ := hT.exists_node_step (d := d) (D := D) (Δ := Δ)
      ((Nat.mul_le_mul_right Δ hdeg').trans hN) (.fin hk) (.fin hL) (.fin (hlam.mulNat hτ)) eR eR' href
      (fun a j => ((h a).2.2 j).1) (C := fun a j => C ⟨a, j⟩) eC (fun a j => (hC ⟨a, j⟩).1)
      (fun a j => (hC ⟨a, j⟩).2.1) (y := fun a j => y ⟨a, j⟩) ey
      fun a j i => ((hy ⟨a, j⟩).1 i).elim (fun hi => ((h a).2.2 j).2.2 hi) fun hi => hi ▸ Submodule.zero_mem _
    have hlen (a) := node_length_le (hR.one_le a).1 (hR.one_le a).2.1 (hR.le a) (hLτ a)
    simp only [Fintype.card_prod, Fintype.card_fin] at eΨ₀ eY₀
    have hT' := hT.pull (e' := ext e fun a => Fin (k a)) Sigma.fst ptree_ext
    have hR' := hR.pull (e' := ext e fun a => Fin (k a)) Sigma.fst ptree_ext
    have swap : PTree (ext (ext e fun a => Fin (k a)) fun p => J p.1) fun p =>
        ext (ext e J) (fun p => Fin (k p.1)) ⟨⟨p.1.1, p.2⟩, p.1.2⟩ :=
      (PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd
    obtain ⟨Ψ, Y', eΨ, eY', h'⟩ := ih (3 * d) (D / 2) _ (lam := fun p => lam p.1 * F p.1)
      (B := fun p j => C ⟨p.1, j⟩ p.2) (Y := fun p j => Y₀ p.1 j p.2) (by omega) (hdeg ▸ hN) hT' hR'
      (hlam.mulNat hF).weaken (eC.pull _ (swap.ext_map fun p => K p.1.1))
      ((eY₀.pull _ swap).mono fun p => (Nat.le_mul_of_pos_right _ (hR.one_le p.1.1).2.2).trans (hlen p.1.1))
      fun p => ⟨Nat.mul_le_mul (h p.1).1 (hF₁ p.1),
        (hsub p.1).trans ((Nat.le_of_add_left_le (hsize p.1)).trans (h p.1).2.1),
        fun j => ⟨((hC ⟨p.1, j⟩).2.1 p.2).trans ((h p.1).2.2 j).1, (hC ⟨p.1, j⟩).2.2 p.2, (h₀ p.1).2.1 j p.2⟩⟩
    rw [hdeg] at h'
    have children := eY'.pull (e' := ext (ext (ext e J) fun p => K p.1) fun p => Fin (k p.1.1))
      (fun p => ⟨⟨⟨p.1.1.1, p.2⟩, p.1.1.2⟩, p.1.2⟩)
      (((PTree.self.fst.fst.fst.node PTree.self.snd).node PTree.self.fst.fst.snd).node PTree.self.fst.snd)
    have players := UWord.iUnion (e := ext (ext e J) fun p => K p.1) (ι := fun p => Fin (k p.1.1))
      (Ω := fun p => Ω p.1.1) (S := fun p i => Y' ⟨p.1.1, i⟩ p.1.2 p.2)
      (n := fun p => lam p.1.1 * F p.1.1 * (2 * k p.1.1 * F p.1.1) ^ δ) (.fin hk.weaken.weaken) children
    refine ⟨fun a => Ψ₀ a ∪ ⋃ i, Ψ ⟨a, i⟩, fun a j v => ⋃ i, Y' ⟨a, i⟩ j v,
      (eΨ₀.union (.iUnion (n := fun a => lam a * F a * (2 * k a * F a) ^ δ) (.fin hk) eΨ)).mono fun a => ?_,
      players.mono fun p => by simpa using Nat.le_of_add_left_le (hsize p.1.1),
      fun a => ⟨Set.union_subset ((h₀ a).1.trans (Missed.mono hdeg' le_rfl le_rfl))
        (Set.iUnion_subset fun i => (h' ⟨a, i⟩).1), fun j v => Set.iUnion_subset fun i => (h' ⟨a, i⟩).2.1 j v,
        fun j => (((h₀ a).2.2 j).mono subset_rfl (hy ⟨a, j⟩).2 fun _ => subset_rfl).trans
          (.of_subset Set.subset_union_left) fun i => ((h' ⟨a, i⟩).2.2 j).mono
            (fun _ hg => .inr (Set.mem_iUnion.2 ⟨i, hg⟩)) subset_rfl
            fun v _ hg => Set.mem_iUnion.2 ⟨i, hg⟩⟩⟩
    rw [Fintype.card_fin]
    exact (Nat.add_le_add_right ((Nat.mul_le_mul_right _ (by omega)).trans (hlen a)) _).trans (hsize a)

/-- Referee trees arranged in `l` levels. -/
theorem exists_levels (Δ l d : ℕ) : ∃ d' q : ℕ, d ≤ d' ∧ ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) ⦃Ω K J X : α → Type⦄
    [∀ a, Coded (Ω a)] [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Coded (J a)] [∀ a, Finite (J a)]
    [∀ a, Coded (X a)] [∀ a, Fintype (X a)] ⦃U : ∀ a, K a → Submodule F2 (Ω a → F2)⦄
    ⦃V : ∀ a, Submodule F2 (Ω a → F2)⦄ ⦃team : ∀ a, J a → Set (K a)⦄ ⦃c : ∀ a, J a → X a → F2⦄ ⦃k τ M F lam : α → ℕ⦄
    ⦃Γ : ∀ a, (Fin l → J a) → Set (Ω a → F2)⦄,
    Teams e U V team c (d' * Δ) → Referees e X k τ M F → PTime e lam →
    UWord (ext e fun a => Fin l → J a) (fun p => lam p.1) (fun p => Γ p.1 p.2) →
    (∀ a, 1 ≤ lam a ∧ lam a * (2 * k a * F a) ^ q ≤ M a ∧ (∀ j, k a ^ q ≤ (team a j).ncard) ∧
      ∀ ω, Γ a ω ⊆ Missed (U a) (V a) Δ d ∅ 0) →
    ∃ (Ψ : ∀ a, Set (Ω a → F2)) (Y : ∀ a, (Fin l → J a) → K a → Set (Ω a → F2)),
      UWord e (fun a => lam a * (2 * k a * F a) ^ q) Ψ ∧
      UWord (ext (ext e fun a => Fin l → J a) fun p => K p.1)
        (fun p => lam p.1.1 * (2 * k p.1.1 * F p.1.1) ^ q) (fun p => Y p.1.1 p.1.2 p.2) ∧
      ∀ a, Ψ a ⊆ Missed (U a) (V a) Δ d' ∅ 0 ∧ (∀ ω v, Y a ω v ⊆ NormalForm.Poly d' (U a v)) ∧
        ∀ ω, SplitsAdd (Ψ a) (Γ a ω) (Y a ω) := by
  induction l generalizing d with
  | zero =>
    refine ⟨d, 0, le_rfl, fun α e Ω K J X _ _ _ _ _ _ _ U V team c k τ M F lam Γ _ _ _ eΓ h =>
      ⟨fun a => Γ a default, fun _ _ _ => ∅, (eΓ.pull (fun a => ⟨a, default⟩) (PTime.ptree_ext ?_)).mono (by simp),
        .empty, fun a => ⟨(h a).2.2.2 _, by simp, fun ω => .of_subset (by rw [Subsingleton.elim ω default])⟩⟩⟩
    exact .lam (.const _) ((PTree.const .nil).congr fun p => p.2.elim0)
  | succ l ih =>
    set δ := Nat.log 2 (d * Δ) + 1
    obtain ⟨d', q, hd, ih⟩ := ih (3 ^ δ * d)
    refine ⟨d', δ + q + 1, le_trans (Nat.le_mul_of_pos_left d (by positivity)) hd, ?_⟩
    intro α e Ω K J X _ _ _ _ _ _ _ U V team c k τ M F lam Γ hT hR hlam eΓ h
    have hk := hR.ptime_k
    have hF := hR.ptime_F
    have hG (a) : 2 ≤ 2 * k a * F a := by
      obtain ⟨_, _, _⟩ := hR.one_le a
      have : 1 ≤ F a := lt_of_lt_of_le (by positivity) (hR.le a)
      calc 2 = 2 * 1 * 1 := rfl
        _ ≤ _ := by gcongr
    have hsize (a) := levels_length_le (hG a) (lam a) δ q
    have hcard (a j) {n} (hn : n ≤ δ + q + 1) : k a ^ n ≤ (team a j).ncard :=
      (Nat.pow_le_pow_right (hR.one_le a).1 hn).trans ((h a).2.2.1 j)
    -- the lowest level, for each choice of the higher team numbers
    have hT' := hT.pull (e' := ext e fun a => Fin l → J a) _ ptree_ext
    obtain ⟨Γ', Y₁, eΓ', eY₁, h₁⟩ := exists_node Δ _ δ d (d * Δ) _ (Y := fun p j => Γ p.1 (Fin.cons j p.2))
      (Nat.lt_pow_succ_log_self one_lt_two _) (Nat.mul_le_mul_right Δ hd) hT' (hR.pull _ ptree_ext) hlam.weaken hT'.mem
      (eΓ.pull (fun p : Σ q : Σ a, Fin l → J a, J q.1 => ⟨p.1.1, Fin.cons p.2 p.1.2⟩)
        (PTree.self.fst.fst.node (PTime.finCons (n := fun _ => l) .var (PTime.var.pull _ ptree_ext))))
      fun p => ⟨(h _).1, (Nat.le_of_add_right_le (hsize _)).trans (h _).2.1, fun j =>
        ⟨subset_rfl, hcard _ j (by omega), ((h _).2.2.2 _).trans (Missed.le_self _)⟩⟩
    -- the levels above the lowest
    obtain ⟨Ψ, Y₂, eΨ, eY₂, h₂⟩ := ih e (Γ := fun a ω => Γ' ⟨a, ω⟩) hT hR (by ptime) eΓ' fun a =>
      ⟨Nat.mul_pos (h a).1 (Nat.pow_pos (by have := hG a; omega)), (Nat.le_of_add_left_le (hsize a)).trans (h a).2.1,
        fun j => hcard a j (by omega), fun ω => (h₁ ⟨a, ω⟩).1⟩
    have tail : PTree (ext e fun a => Fin (l + 1) → J a) fun p =>
        ext e (fun a => Fin l → J a) ⟨p.1, Fin.tail p.2⟩ := ptree_ext.node (PTime.finTail (n := fun _ => l) .var)
    have head : PTime (ext e fun a => Fin (l + 1) → J a) fun p => p.2 0 := by ptime
    refine ⟨Ψ, fun a ω v => Y₁ ⟨a, Fin.tail ω⟩ (ω 0) v ∪ Y₂ a (Fin.tail ω) v,
      eΨ.mono fun a => Nat.le_of_add_left_le (hsize a),
      ((eY₁.pull (fun p : Σ q : Σ a, Fin (l + 1) → J a, K q.1 => ⟨⟨⟨p.1.1, Fin.tail p.1.2⟩, p.1.2 0⟩, p.2⟩)
        (((tail.node head).pull _ ptree_ext).node PTime.var)).union
        (eY₂.pull (fun p : Σ q : Σ a, Fin (l + 1) → J a, K q.1 => ⟨⟨p.1.1, Fin.tail p.1.2⟩, p.2⟩)
          (tail.ext_map fun p => K p.1))).mono fun p => hsize _,
      fun a => ⟨(h₂ a).1, fun ω v => Set.union_subset (((h₁ ⟨a, _⟩).2.1 (ω 0) v).trans (Poly.mono hd le_rfl))
        ((h₂ a).2.1 _ v), fun ω => ?_⟩⟩
    have split := (h₁ ⟨a, Fin.tail ω⟩).2.2 (ω 0)
    rw [Fin.cons_self_tail] at split
    exact split.trans (((h₂ a).2.2 _).mono subset_rfl subset_rfl fun v => Set.subset_union_right)
      fun v => .of_subset_player (v := v) Set.subset_union_left

end Pke.UNormalForm
