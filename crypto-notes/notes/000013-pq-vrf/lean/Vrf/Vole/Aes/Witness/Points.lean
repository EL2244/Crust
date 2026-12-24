import Vrf.Vole.Aes.Proof.InUse
/-! # The count counts something

The premises of the count hold for the proof in use (`level_cutAt`, `ciphers_ops`). Here: some first message has a point for every
challenge, so no bound below 2^b holds; and if all keys give one permutation, some first message has 2^(128τ) points. -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Common Finset Function Equiv Cipher Gadget Shape _root_.Vrf.Vole.Count

/-- Parameter sets of these shapes exist, with distinct challenges in a field of 2^128 elements. -/
theorem params_exist {τ b c : ℕ} (h : 0 < b / τ ∧ τ ≤ 20 ∧ b / τ < 22 ∧ c ≤ 256)
    (hb : ∑ i : Fin τ, (b / τ + (if i.val < b % τ then 1 else 0) - 1 + 1) ≤ 128) :
    ∃ P : Params, P.Ok ∧ Injective P.G.lift ∧ Shares P.G τ b ∧ P.c = c := by
  let n (i : Fin τ) := b / τ + (if i.val < b % τ then 1 else 0) - 1
  have r : Module.finrank F2 (GaloisField 2 128) = 128 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.1 (show Module.finrank F2 (Bits {p : Σ i, Fin (n i + 1) // True}) ≤
    Module.finrank F2 (GaloisField 2 128) by simpa [r] using hb)
  let G : Gadget :=
    { K := GaloisField 2 128, E := Empty, Spare := Empty, τ := τ, n := n, lead _ := True, lift := f, finK := Fintype.ofFinite _
      free := 0, f := Empty.elim, g := Empty.elim, weight := Empty.elim, res := 0, treeWeight _ := 0 }
  refine ⟨⟨G, 0, c, 0, 0, 0, 0, Unit, Unit, _, fun _ k => k.elim0, fun _ k => k.elim0, id, .ofFinrankEq _ _ (by simpa using r.symm),
      Empty.elim, Empty.elim, fun x _ => x⟩,
    ⟨h.2.1, fun i => ?_, fun _ => trivial, by simp, h.2.2.2, fun e => e.elim, fun e => e.elim, fun e => e.elim,
      fun _ _ e => congrFun e 0, by simp⟩,
    hf, ⟨rfl, fun i => ?_⟩, rfl⟩
  · show n i < 22; simp only [n]; split <;> omega
  · show n i + 1 = _; simp only [n]; omega
theorem crate_exists : ∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)],
    ∃ P : Params, P.Ok ∧ Injective P.G.lift ∧ Shares P.G s.1 s.2.1 ∧ P.c = s.2.2 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨params_exist (by decide) (by decide), params_exist (by decide) (by decide), params_exist (by decide) (by decide)⟩

variable (P : Params) (g : (z : Z P) → V P z) (σ : Dg)
/-- The leaves that an opening gives. -/
def seedsOf (c : P.G.Chal) (o : P.G.Pos → Blk) : P.G.Leaves Blk :=
  fun i => regrown (fun n p s => val g (node P σ i n p s)) (part c i) fun t => o ⟨i, t⟩
theorem mem_pointSet (F : P.S.First) (c o) (h : ∀ i j, j ≠ part c i → com (ops P) g σ i j (seedsOf P g σ c o i j) = F.1 i j) :
    (c, tagsOf (ops P) g σ F c (seedsOf P g σ c o)) ∈ pointSet (ops P) g σ F := by
  let π : Proof (ops P) := ⟨(), F.2.1, F.2.2, o, fun i => F.1 i (part c i), (), 0, (), nofun, 0, c, ⟨0, Nat.two_pow_pos 32⟩⟩
  have r : val g ((ops P).T.regrow σ c o) = some (seedsOf P g σ c o) := by
    show val g (some <$> allD fun i => regrowTree (node P σ i) (P.G.n i) (part c i) fun t => o ⟨i, t⟩) = _
    rw [val_map, val_allD]; exact congrArg some (funext fun i => val_regrowTree ..)
  obtain ⟨y, e⟩ : ∃ y, val g ((ops P).recover σ π) = some y ∧ y.1 = F := by
    simp only [Ops.recover, val_bind, π, r, val_allD, val_all, val_pure, val_ite, Option.some.injEq, exists_eq_left']
    refine Prod.ext (funext fun i => funext fun j => ?_) rfl
    by_cases k : j = part c i
    · simp only [k, if_true]
    · simp only [k, if_false]; exact h i j k
  obtain ⟨s, e', -, q⟩ := recover_some (ops P) g σ (π := π) (F := F) (q := y.2) (by rw [e.1, ← e.2])
  obtain rfl : seedsOf P g σ c o = s := Option.some.inj (r.symm.trans e')
  exact ⟨π, rfl, by rw [e.1, ← e.2]; exact congrArg some (Prod.ext rfl (by rw [e.2]; exact q))⟩

/-- All nodes of a level, from two top nodes that are zero. -/
def grown (T : Nodes (Fin 128)) : (n : ℕ) → Idx n → Blk
  | 0, _ => 0
  | n + 1, j => kid T (Fin.init j) (grown T n (Fin.init j)) (j (Fin.last _))
theorem exists_siblings (T : Nodes (Fin 128)) {n} (hid : Idx n) : ∃ sib, ∀ j, j ≠ hid → regrown T hid sib j = grown T n j := by
  induction n with
  | zero => exact ⟨0, fun j h => by rw [regrown_zero, if_neg h]; rfl⟩
  | succ n ih =>
    obtain ⟨sib, h⟩ := ih (Fin.init hid)
    refine ⟨Fin.snoc sib (grown T _ (Fin.snoc (Fin.init hid) (hid (Fin.last _) + 1))), fun j ne => ?_⟩
    rw [regrown_succ, if_neg ne, Fin.snoc_last, Fin.init_snoc]
    split
    · next e =>
      have : j (Fin.last _) = hid (Fin.last _) + 1 :=
        (F2_ne _ _).1 fun x => ne (by rw [← Fin.snoc_init_self j, e, x, Fin.snoc_init_self])
      rw [← e, ← this, Fin.snoc_init_self]
    · next e => rw [h _ e, grown]
/-- Whatever the tables are, some first message has a point for every challenge. -/
theorem chal_le_points : ∃ F, Fintype.card P.G.Chal ≤ (pointSet (ops P) g σ F).ncard := by
  choose sib h using fun (c : P.G.Chal) i => exists_siblings (fun n p s => val g (node P σ i n p s)) (part c i)
  refine ⟨(fun i j => com (ops P) g σ i j (grown (fun n p s => val g (node P σ i n p s)) _ j), 0, 0), ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn _ (fun c _ => mem_pointSet P g σ _ c (fun p => sib c p.1 p.2) fun i j k =>
    congrArg _ (h c i j k)) (fun a _ b _ e => congrArg Prod.fst e) (Set.toFinite _)

theorem regrown_last (T : Nodes (Fin 128)) {n} (v : Blk) (j : Idx n) : regrown T 0 (fun u => if u = Fin.last n then v else 0) j =
    (if j = Pi.single (Fin.last n) 1 then v else 0) + regrown T 0 0 j := by
  have one : ∀ {k} (j : Bits (Fin (k + 1))), j = Pi.single (Fin.last k) 1 ↔ j ≠ 0 ∧ Fin.init j = Fin.init (0 : Bits (Fin (k + 1))) := fun j =>
    ⟨fun e => ⟨by simp [e], funext fun i => by simp [e, Fin.init, (Fin.castSucc_lt_last i).ne]⟩, fun e => funext fun i => by
      have z : ∀ i, j (Fin.castSucc i) = 0 := congrFun e.2
      induction i using Fin.lastCases with
      | last => simpa using (f2 _).resolve_left fun x => e.1 (funext fun i => Fin.lastCases x z i)
      | cast i => simp [z, (Fin.castSucc_lt_last i).ne]⟩
  cases n with
  | zero => simp only [one]; by_cases a : j = 0 <;> simp [regrown_zero, a, Subsingleton.elim (Fin.init j) (Fin.init (0 : Bits (Fin (0 + 1))))]
  | succ n =>
    have : Fin.init (fun u => if u = Fin.last (n + 1) then v else 0) = Fin.init (0 : Fin (n + 2) → Blk) :=
      funext fun i => by simp [Fin.init, (Fin.castSucc_lt_last i).ne]
    rw [regrown_succ, regrown_succ, this]
    by_cases a : j = 0 <;> by_cases b : Fin.init j = Fin.init (0 : Idx (n + 1)) <;> simp only [one, a, b, ne_eq] <;> simp
theorem sum_last (T : Nodes (Fin 128)) {n} (t : Fin (n + 1)) (v : Blk) :
    ∑ j : Idx n with j t ≠ 0, regrown T 0 (fun u => if u = Fin.last n then v else 0) j =
      (if t = Fin.last n then v else 0) + ∑ j : Idx n with j t ≠ 0, regrown T 0 0 j := by
  rw [sum_congr rfl fun j _ => regrown_last T v j, sum_add_distrib, sum_ite_eq']
  by_cases h : t = Fin.last n <;> simp [h]
theorem pigeon {α β : Type} [Fintype α] (f : α → β) (A : Finset β) (m : ∀ s, f s ∈ A) (ne : A.Nonempty) {n : ℕ}
    (h : #A * n ≤ Fintype.card α) : ∃ y, ∃ S : Finset α, n ≤ #S ∧ ∀ v ∈ S, f v = y :=
  let ⟨y, _, e⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := univ) (fun v _ => m v) ne h
  ⟨y, _, e, fun _ hv => (mem_filter.1 hv).2⟩
/-- If the commitments of each leaf take at most 2^k values, then some first message has 2^((128 - k)τ) points. -/
theorem few_values (ok : P.Ok) (inj : Injective P.G.lift) {k : ℕ} (hk : k ≤ 128)
    (h : ∀ i j, ∃ A : Finset (Bits (Fin P.c)), #A ≤ 2 ^ k ∧ ∀ s, com (ops P) g σ i j s ∈ A) :
    ∃ F, (2 ^ (128 - k)) ^ P.G.τ ≤ (pointSet (ops P) g σ F).ncard := by
  have z : spot (0 : P.G.Chal) = 0 := funext fun p => by simp [spot, join]
  have zi : ∀ i, part (0 : P.G.Chal) i = 0 := fun i => by rw [part, z]; rfl
  let r (i j) : Blk := regrown (fun n p s => val g (node P σ i n p s)) (0 : Idx (P.G.n i)) 0 j
  let f (i) (v : Blk) := com (ops P) g σ i (Pi.single (Fin.last _) 1) (v + r i (Pi.single (Fin.last _) 1))
  have pick (i : Fin P.G.τ) : ∃ y, ∃ S : Finset Blk, 2 ^ (128 - k) ≤ #S ∧ ∀ v ∈ S, f i v = y := by
    obtain ⟨A, a, m⟩ := h i (Pi.single (Fin.last _) 1)
    exact pigeon (f i) A (fun v => m _) ⟨_, m 0⟩ ((Nat.mul_le_mul_right _ a).trans_eq (by rw [← pow_add, card_blk]; congr 1; omega))
  choose y S hy hS using pick
  refine ⟨(fun i j => if j = Pi.single (Fin.last _) 1 then y i else com (ops P) g σ i j (r i j), 0, 0), ?_⟩
  refine le_trans (b := (Fintype.piFinset S : Set (Fin P.G.τ → Blk)).ncard) ?_ ?_
  · rw [Set.ncard_coe_finset, Fintype.card_piFinset]
    exact le_trans (by simp) (prod_le_prod' (s := univ) fun i _ => hy i)
  refine Set.ncard_le_ncard_of_injOn _ (fun v hv => mem_pointSet P g σ _ 0 (fun p => if p.2 = Fin.last _ then v p.1 else 0)
    fun i j _ => ?_) (fun a _ b _ e => ?_) (Set.toFinite _)
  · simp only [seedsOf, zi, regrown_last]
    split
    · next e => subst e; exact hS i _ (Fintype.mem_piFinset.1 (mem_coe.1 hv) i)
    · rw [zero_add]
  · funext i k
    have := congrFun (inj (congrFun (congrArg (·.2.1) e) (.inl (.inl k)))) ⟨⟨i, Fin.last _⟩, ok.lead i⟩
    simp only [corrected, ok.lead i, dif_pos, z, Pi.zero_apply, zero_smul, add_zero, rows, Prod.fst_sum, Finset.sum_apply, share,
      Sum.elim_inl, id, seedsOf, zi] at this
    have s (v : Blk) := congrFun (sum_last (fun n p s => val g (node P σ i n p s)) (Fin.last (P.G.n i)) v) k
    simp only [Finset.sum_apply, if_true, Pi.add_apply] at s
    exact add_right_cancel ((s _).symm.trans (this.trans (s _)))
/-- If all keys give one permutation, then some first message has 2^(128τ) points. -/
theorem equal_keys (ok : P.Ok) (inj : Injective P.G.lift) (h) (π : Perm Blk) (ω : Dg → Perm Blk) :
    ∃ F, (2 ^ 128) ^ P.G.τ ≤ (pointSet (ops P) (tables P h (fun _ => π, ω)) σ F).ncard :=
  few_values P _ σ ok inj (k := 0) (Nat.zero_le _) fun i j => ⟨{0}, le_rfl, fun s => mem_singleton.2
    (((ciphers_ops ok h _ σ).2 i j _).trans (by rw [blk_self]; exact map_zero (cutAt P.c)))⟩
end Vrf.Vole.Aes
