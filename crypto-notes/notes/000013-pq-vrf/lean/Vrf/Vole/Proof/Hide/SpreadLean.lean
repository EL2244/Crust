import Vrf.Vole.Proof.Hide.Spread
/-! # The points of a slim proof are spread -/
noncomputable section
namespace Vrf.Vole
open Classical Common Function Gadget Shape Vrf.Ahead
open scoped ENNReal
section One
variable {Z H : Type} {V : Z → Type} {g g' : (z : Z) → V z} (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)) (a δ : Bits H)
theorem reveal_called (n : ℕ) (j : Idx n) {z} (h : called g (revealTree T a δ n j) z) :
    ∃ t < n, ∃ p, called g (T t p (val g (growTree T a δ t) p)) z := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    simp only [revealTree, called_bind, called_pure, or_false, val_revealTree] at h
    exact h.elim (fun h => (ih _ h).imp fun t e => ⟨Nat.lt_succ_of_lt e.1, e.2⟩) fun h => ⟨n, n.lt_succ_self, _, h⟩
theorem regrow_called (n : ℕ) (j : Idx n) {z} (h : called g (regrowTree T n j (val g (revealTree T a δ n j)).1) z) :
    ∃ t < n, ∃ p, called g (T t p (val g (growTree T a δ t) p)) z := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    simp only [regrowTree, revealTree, val_bind, val_pure, Fin.init_snoc, called_bind, called_pure, or_false, split, called_all,
      called_ite] at h
    refine h.elim (fun h => (ih _ h).imp fun t e => ⟨Nat.lt_succ_of_lt e.1, e.2⟩) fun ⟨p, h⟩ => ⟨n, n.lt_succ_self, p, ?_⟩
    split at h
    · exact h.elim
    · next e => rwa [val_regrowTree g T a δ n _ p fun e' => e (congrArg some e')] at h
/-- The nodes below level t, off the path q above it, that take only turns 1 after it. -/
def Moved (t : ℕ) (q : ℕ → F2) {m : ℕ} (j : Idx m) : Prop := t ≤ m ∧ ∀ k : Fin (m + 1), (k.val < t → j k = q k) ∧ (t < k → j k = 1)
theorem grow_shift (t : ℕ) (q : ℕ → F2) (b : Bits H) (n : ℕ)
    (h : ∀ m < n, ∀ p s s', val g' (T m p s') = val g (T m p s) + if m + 1 = t ∧ ∀ k : Fin (m + 1), p k = q k then b else 0) (j : Idx n) :
    val g' (growTree T (a + if t = 0 then b else 0) δ n) j = val g (growTree T a δ n) j + if Moved t q j then b else 0 := by
  induction n with
  | zero =>
    have : Moved t q j ↔ t = 0 := ⟨fun h => Nat.le_zero.1 h.1, fun e => ⟨e.le, fun k => by simp [e]⟩⟩
    simp only [growTree, val_pure, this, add_right_comm]
  | succ n ih =>
    simp only [growTree, val_bind, val_split, reduceCtorEq, if_false, ih fun m e => h m (Nat.lt_succ_of_lt e),
      h n n.lt_succ_self _ (val g (growTree T a δ n) (Fin.init j)), smul_add]
    rw [add_add_add_comm]
    refine congrArg _ ?_
    simp only [Moved, Fin.forall_fin_succ' (n := n + 1), Fin.val_castSucc, Fin.val_last, Fin.init]
    rcases Nat.lt_trichotomy t (n + 1) with e | rfl | e
    · have e' : t ≤ n := by omega
      rcases F2_cases (j (Fin.last _)) with l | l <;> simp [e.ne', e, e.le, e', l, Nat.not_lt.2 e.le]
    · simp [fun k : Fin (n + 1) => k.2, fun k : Fin (n + 1) => Nat.not_lt.2 k.2.le]
    · simp [e.ne, Nat.not_le.2 e, Nat.not_le.2 (Nat.lt_of_succ_lt e)]
theorem sum_moved {n : ℕ} (t t' : Fin (n + 1)) (y : F2) (b : Bits H) :
    ∑ j : Idx n with j t' ≠ y, (if Moved t (fun _ => 1) j then b else 0) = if t' = t then b else 0 := by
  have m (j : Idx n) : Moved t (fun _ => 1) j ↔ ∃ β, j = update (1 : Idx n) t β := by
    refine ⟨fun h => ⟨j t, funext fun k => ?_⟩, by rintro ⟨β, rfl⟩; exact ⟨Nat.le_of_lt_succ t.2, fun k =>
      ⟨fun e => update_of_ne (Fin.ne_of_val_ne e.ne) .., fun e => update_of_ne (Fin.ne_of_val_ne e.ne') ..⟩⟩⟩
    rcases lt_trichotomy k t with e | rfl | e
    exacts [by rw [update_of_ne e.ne]; exact (h.2 k).1 e, by rw [update_self], by rw [update_of_ne e.ne']; exact (h.2 k).2 e]
  rw [Finset.sum_filter, Finset.sum_eq_add (update (1 : Idx n) t 0) (update (1 : Idx n) t 1) (fun e => by simpa using congrFun e t)
    (fun j _ n => ?_) (by simp) (by simp), if_pos ((m _).2 ⟨_, rfl⟩), if_pos ((m _).2 ⟨_, rfl⟩)]
  · by_cases e : t' = t
    · subst e; rcases F2_cases y with rfl | rfl <;> simp
    · simp only [update_of_ne e, if_neg e, add_self2]
  · rw [if_neg (c := Moved ..), ite_self]
    rw [m]; rintro ⟨β, rfl⟩; rcases F2_cases β with rfl | rfl <;> simp at n
theorem sum_forms {G : Gadget} (x c : G.Chal) {p} (hp : x p = 1) (b : Bits H) : ∑ q, x q • ∑ j : Idx (G.n q.1.1) with j q.1.2 ≠ c q,
    (if q.1.1 = p.1.1 ∧ Moved p.1.2 (fun _ => 1) j then b else 0) = b := by
  rw [Finset.sum_eq_single p]
  · simp only [eq_self, true_and, sum_moved, hp, if_true, one_smul]
  · rintro ⟨⟨i, t⟩, h⟩ - n
    by_cases e : i = p.1.1
    · subst e
      simp only [eq_self, true_and, sum_moved]
      rw [if_neg fun e => n (by subst e; rfl), smul_zero]
    · simp [e]
  · simp
end One
theorem U_through {A J P Y O : Type} [Finite A] [Nonempty A] [Finite J] [Finite P] [Finite Y] [Nonempty Y] [Finite O] [Nonempty O]
    {pt : J → P} (h : Injective pt) (e : O ≃ A × (J → Y)) (K : O → (P → Y) → ℝ≥0∞) (k : ∀ o x y, K o (extend pt y x) = K o x) :
    (mean (U O) fun o => mean (U (P → Y)) (K o)) = mean (U (A × (P → Y))) fun ω => K (e.symm (ω.1, ω.2 ∘ pt)) ω.2 := by
  have (a : A) := U_extend h fun x => K (e.symm (a, x ∘ pt)) x
  simp only [k, extend_comp h] at this
  rw [U_prod]; simp only [← this]
  rw [mean_comm, mean_comm (U A)]
  refine congrArg _ (funext fun x => ?_)
  rw [← U_equiv e.symm, U_prod]
namespace LeanForm
variable (F : LeanForm)
abbrev N := Σ i : Fin F.G.τ, Σ t : Fin (F.G.n i), Idx t
abbrev Ω := (Fin F.G.τ → Bits F.Head) × (F.N → Bits F.Head)
def table (x : F.N → Bits F.Head) : (z : F.Z) → F.V z
  | .node _ p _ => x p
  | _ => Classical.arbitrary _
def onp (c : F.G.Chal) (p : F.G.Inner) : F.N := ⟨p.1, p.2, F.G.path c p⟩
theorem onp_inj (c) : Injective (F.onp c) := by rintro ⟨i, t⟩ ⟨i', t'⟩ e; cases e; rfl
def opn (δ : Bits F.Head) (c : F.G.Chal) (ω : F.Ω) : F.G.Pos → Bits F.Head := (Equiv.ofBijective _ (leanHidden_bijective F.G δ c)).symm (ω.1, ω.2 ∘ F.onp c)
def regrow (σ : F.z.Salt) (c : F.G.Chal) (o : F.G.Pos → Bits F.Head) : Prog F.Z F.V (Option (F.G.Leaves (Bits F.Head))) :=
  some <$> allD fun i => regrowTree (F.node σ i) (F.G.n i) (part c i) fun t => o ⟨i, t⟩
def gr (σ : F.z.Salt) (δ : Bits F.Head) (ω : F.Ω) (i : Fin F.G.τ) (m : ℕ) (j : Idx m) : Bits F.Head := val (F.table ω.2) (growTree (F.node σ i) (ω.1 i) δ m) j
theorem spots_regrow (σ c o) : Spots F.isNode (fun | .node _ p _ => {p} | _ => (∅ : Set F.N)) (F.regrow σ c o) Set.univ :=
  spots_map _ <| (spots_allD (fun i => spots_regrowTree (fun t p => {y : F.N | y.1 = i ∧ (⟨y.2.1, y.2.2⟩ : Σ t, Idx t) = ⟨t, p⟩})
    (fun x y e => Set.disjoint_left.2 fun p h h' => e (h.2.symm.trans h'.2)) _ _ _ fun t p s => by
      rw [node_eq]; exact spots_call ⟨_, _, _, rfl⟩ ⟨_, rfl⟩ (by rintro _ rfl; exact ⟨rfl, rfl⟩)) fun i j e => by
      simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      exact fun _ _ _ _ _ _ => Set.disjoint_left.2 fun p h h' => e (h.1.symm.trans h'.1)).mono (Set.subset_univ _)
theorem explained (σ δ c) (ω : F.Ω) (i) : val (F.table ω.2) (revealTree (F.node σ i) (ω.1 i) δ _ (part c i)) =
      (fun t => F.opn δ c ω ⟨i, t⟩, δ + above F.G (F.opn δ c ω) i (F.G.n i + 1)) ∧
    ∀ t : Fin (F.G.n i), called (F.table ω.2) (revealTree (F.node σ i) (ω.1 i) δ _ (part c i))
      (.node σ ⟨i, t, F.G.path c ⟨i, t⟩⟩ (δ + above F.G (F.opn δ c ω) i (t + 1))) := by
  have e : leanHidden F.G δ c (F.opn δ c ω) = (ω.1, ω.2 ∘ F.onp c) :=
    (Equiv.ofBijective _ (leanHidden_bijective F.G δ c)).apply_symm_apply _
  have := reveal_explained (F.table ω.2) (F.node σ i) δ _ (part c i) (fun t => F.opn δ c ω ⟨i, t⟩) fun t => by
    rw [node_eq]; exact (congrFun (congrArg Prod.snd e) ⟨i, t⟩).symm
  rw [show F.opn δ c ω ⟨i, 0⟩ + (part c i 0 + 1) • δ = ω.1 i from congrFun (congrArg Prod.fst e) i] at this
  exact ⟨this.1, fun t => (this.2 _).2 ⟨t, by rw [node_eq]; exact (called_call _).2 rfl⟩⟩
theorem node_called {σ δ ω i z} (h : ∃ t < F.G.n i, ∃ p, called (F.table ω.2) (F.node σ i t p (F.gr σ δ ω i t p)) z) :
    ∃ p : F.N, z = .node σ p (F.gr σ δ ω p.1 p.2.1 p.2.2) := by
  obtain ⟨t, ht, p, h⟩ := h
  exact ⟨⟨i, ⟨t, ht⟩, p⟩, (called_call _).1 (F.node_eq σ i ⟨t, ht⟩ p _ ▸ h)⟩
theorem gr_shift (σ δ i₀) (t : ℕ) (q : ℕ → F2) (b : Bits F.Head) : ∃ e : F.Ω ≃ F.Ω, ∀ ω i m, m ≤ F.G.n i → ∀ j : Idx m,
    F.gr σ δ (e ω) i m j = F.gr σ δ ω i m j + if i = i₀ ∧ Moved t q j then b else 0 := by
  refine ⟨Equiv.addRight (fun i => if t = 0 then (if i = i₀ then b else 0) else 0, fun p : F.N =>
    if p.2.1.val + 1 = t ∧ ∀ k : Fin (p.2.1.val + 1), p.2.2 k = q k then (if p.1 = i₀ then b else 0) else 0), fun ω i m hm j => ?_⟩
  refine (grow_shift (g := F.table ω.2) (F.node σ i) (ω.1 i) δ t q (if i = i₀ then b else 0) m (fun k hk p s s' => ?_) j).trans ?_
  · rw [F.node_eq σ i ⟨k, hk.trans_le hm⟩, F.node_eq σ i ⟨k, hk.trans_le hm⟩]; rfl
  · by_cases e : i = i₀ <;> simp [e, gr]
theorem gr_unif (σ δ i m) (hm : m ≤ F.G.n i) (j : Idx m) (s) :
    mean (U F.Ω) (fun ω => ind (F.gr σ δ ω i m j = s)) = (2 ^ Fintype.card F.Head)⁻¹ := by
  refine (U_shift _ (fun b => ?_) s).trans (by simp [Nat.card_eq_fintype_card])
  obtain ⟨e, he⟩ := F.gr_shift σ δ i m (fun k => if h : k < m + 1 then j ⟨k, h⟩ else 0) b
  refine ⟨e, fun ω => (he ω i m hm j).trans (by rw [if_pos ⟨rfl, le_rfl, fun k => ⟨fun _ => by simp [k.2], fun h => ?_⟩⟩])⟩
  have := k.2; omega
theorem veil_spread (used : ∀ e, F.G.g e ≠ 0) : F.veil.Spread (2 / 2 ^ Fintype.card F.Head) := by
  have opened (σ δ c) (ω : F.Ω) (i j) (n : j ≠ part c i) : val (F.table ω.2) (regrowTree (F.node σ i) (F.G.n i) (part c i)
      fun t => F.opn δ c ω ⟨i, t⟩) j = F.gr σ δ ω i _ j := by
    have := val_regrowTree (F.table ω.2) (F.node σ i) (ω.1 i) δ _ _ _ n
    rwa [(F.explained σ δ c ω i).1] at this
  have nodes (σ δ c) (ω : F.Ω) (z) (h : noted (F.table ω.2) (F.regrow σ c (F.opn δ c ω)) (fun _ => none) z ≠ none) :
      ∃ p : F.N, z = .node σ p (F.gr σ δ ω p.1 p.2.1 p.2.2) := by
    simp only [noted_ne, regrow, called_map, called_allD, ne_eq, not_true, or_false] at h
    obtain ⟨i, h⟩ := h
    exact F.node_called (regrow_called _ (ω.1 i) δ _ (part c i) (by rw [(F.explained σ δ c ω i).1]; exact h))
  refine F.veil.spread_of (ε' := (2 ^ Fintype.card F.Head)⁻¹) le_rfl fun σ w c _ => ⟨F.Ω, inferInstance, inferInstance,
    fun ω => F.veil.inTree σ w c (F.opn (w ∘ .inl) c ω) (), fun ω i => val (F.table ω.2) (regrowTree (F.node σ i) (F.G.n i) (part c i)
      fun t => F.opn (w ∘ .inl) c ω ⟨i, t⟩), fun ω => noted (F.table ω.2) (F.regrow σ c (F.opn (w ∘ .inl) c ω)) fun _ => none,
    fun z H => ?_, fun ω z h => (nodes σ _ c ω z h).elim fun _ e => ⟨_, _, e⟩, fun _ _ _ _ => F.veil.not_label, fun z => ?_,
    fun hidden fix k l => ?_⟩
  · change (mean (unif (F.G.Pos → Bits F.Head)) fun o => mean (unif Unit) fun _ =>
      mean (lawWith (ro Pt.law) (F.regrow σ c o) fun _ => none) (H (F.veil.inTree σ w c o () z))) = _
    have law (o φ) := (F.spots_regrow σ c o).law Pt.law F.table (by rintro _ x y ⟨σ, p, s, rfl⟩ h; exact h _ rfl)
      (by rintro _ ⟨σ, p, s, rfl⟩; rw [law_of_U]; exact U_map_eval _) (T := fun _ => none) (fun _ _ _ _ => rfl) φ
    let K (o : F.G.Pos → Bits F.Head) (x : F.N → Bits F.Head) := H (F.veil.inTree σ w c o () z)
      (val (F.table x) (F.regrow σ c o), noted (F.table x) (F.regrow σ c o) fun _ => none)
    have k (o x y) : K o (extend (F.onp c) y x) = K o x := by
      have e' : ∀ z, (∃ p s, z = .node σ p s ∧ ¬ F.veil.onPath c p) → F.table (extend (F.onp c) y x) z = F.table x z := by
        rintro _ ⟨p, s, rfl, h⟩
        exact extend_apply' _ _ _ (by rintro ⟨p, rfl⟩; exact h rfl)
      have hon := F.veil.regrow_only σ c o
      change Only _ (F.regrow σ c o) at hon
      simp only [K, hon.val_eq e']
      congr 2; funext z
      simp only [noted, hon.called_iff e']
      split
      · next h => rw [e' z (hon.called h)]
      · rfl
    simp only [mean_const, law, ← U_eq]
    refine Eq.trans ?_ (show mean (U F.Ω) (fun ω => K (F.opn (w ∘ .inl) c ω) ω.2) = _ by simp [K, regrow])
    exact U_through (F.onp_inj c) (Equiv.ofBijective _ (leanHidden_bijective F.G (w ∘ .inl) c)) K k
  · refine le_trans (mean_ind_mono (E' := fun ω => (∃ p : F.N, z = .node σ p (F.gr σ (w ∘ .inl) ω p.1 p.2.1 p.2.2)) ∨
      ∃ i j, z = .leaf σ i j (F.gr σ (w ∘ .inl) ω i _ j)) _ fun ω _ h => ?_) (le_trans ?_ (le_mul_of_one_le_left' one_le_two))
    · rcases h with h | (h | ⟨i, h⟩) | ⟨i, j, n, h⟩
      · exact .inl (nodes σ _ c ω z h)
      · obtain ⟨p, rfl⟩ := (F.nodes_ne_none (σ := σ) (δ := w ∘ .inl) (c := c) (z := z)).1 h
        exact .inl (F.node_called (reveal_called _ _ _ _ _ ((F.explained σ _ c ω p.1).2 p.2)))
      · refine .inr ⟨i, part c i, h.trans (congrArg _ ?_)⟩
        exact (congrArg Prod.snd (F.explained σ _ c ω i).1).symm.trans (val_revealTree ..)
      · exact .inr ⟨i, j, h.trans (congrArg _ (opened σ _ c ω i j n))⟩
    · cases z with
      | node σ' p s =>
        refine (mean_ind_mono _ fun ω _ h => ?_).trans (F.gr_unif σ (w ∘ .inl) p.1 p.2.1 p.2.1.2.le p.2.2 s).le
        obtain ⟨_, h⟩ | ⟨_, _, h⟩ := h <;> cases h
        rfl
      | leaf σ' i j s =>
        refine (mean_ind_mono _ fun ω _ h => ?_).trans (F.gr_unif σ (w ∘ .inl) i _ le_rfl j s).le
        obtain ⟨_, h⟩ | ⟨_, _, h⟩ := h <;> cases h
        rfl
      | _ => exact (mean_le _ fun u _ => (ind_neg (by rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h)).le).trans zero_le
  · rw [mean_comm]
    refine mean_le _ fun τ _ => (U_shift (M := Bits F.Head) _ (fun b => ?_) l).trans_le (by simp [Nat.card_eq_fintype_card])
    obtain ⟨p, hp⟩ := exists_one (used k)
    obtain ⟨e, he⟩ := F.gr_shift σ (w ∘ .inl) p.1.1 p.1.2 (fun _ => 1) b
    refine ⟨e, fun ω => (label_shift (S := F.S) (fun i j => Sum.elim (if i = p.1.1 ∧ Moved p.1.2 (fun _ => 1) j then b else 0) 0)
      (fun i j n => ?_) fix k).trans (congrArg _ ?_)⟩
    · funext a; cases a <;> simp [share, opened σ _ c _ i j n, he _ i _ le_rfl]
    · refine Eq.trans ?_ (sum_forms (F.G.g k) c hp b)
      simp only [map_sum, map_smul]; rfl
end LeanForm
end Vrf.Vole
