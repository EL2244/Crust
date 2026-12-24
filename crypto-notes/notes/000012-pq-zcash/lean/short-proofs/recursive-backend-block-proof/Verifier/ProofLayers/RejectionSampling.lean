import Verifier.ProofLayers.UniformCoinDecoding
/-! Sampling with refusals: the first value that passes; q distinct positions. -/
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists Finset
open UniformProbability (Pr Pr_mono Pr_false)
variable {Ω Z C α : Type}
theorem Pr_sym [Fintype Ω] [Fintype Z] {d : Ω → Z → Prop} (u : ∀ ω z z', d ω z → d ω z' → z = z')
    (h : ∀ z z', ∃ τ : Ω → Ω, τ.Injective ∧ ∀ ω, d ω z → d (τ ω) z') (p : Z → Prop) : Pr (fun ω => ∃ z, d ω z ∧ p z) ≤ Pr p := by
  classical
  by_cases x : ∃ ω z, d ω z
  swap; · rw [Pr_false fun ω ⟨z, a, _⟩ => x ⟨ω, z, a⟩]; exact UniformProbability.Pr_nonneg _
  obtain ⟨ω, z0, -⟩ := x; have : Nonempty Ω := ⟨ω⟩; have : Nonempty Z := ⟨z0⟩
  have le : ∀ z z', #{ω | d ω z} ≤ #{ω | d ω z'} := fun z z' => have ⟨τ, a, b⟩ := h z z'; card_le_card_of_injOn τ (fun ω m => by simpa using b ω (by simpa using m)) a.injOn
  have k : ∀ s : Finset Z, #(s.biUnion fun z => {ω | d ω z}) = #s * #{ω | d ω z0} := fun s => by
    rw [card_biUnion fun z _ z' _ n => disjoint_left.2 fun ω a b => n (u ω _ _ (by simpa using a) (by simpa using b))]
    exact sum_const_nat fun z _ => le_antisymm (le ..) (le ..)
  unfold Pr; rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)]; norm_cast
  calc _ = #((univ.filter p).biUnion fun z => {ω | d ω z}) * Fintype.card Z := by congr 2; ext; simp [and_comm]
    _ ≤ _ := by rw [k, mul_assoc, mul_comm _ (Fintype.card Z), ← card_univ (α := Z), ← k]; gcongr; exact card_le_univ _
theorem Pr_first [Fintype C] [DecidableEq C] (Zs : Finset C) (N) (p : Zs → Prop) :
    Pr (fun ω : Fin N → C => ∃ z : Zs, (List.ofFn ω).find? (· ∈ Zs) = some z.1 ∧ p z) ≤ Pr p :=
  Pr_sym (fun _ _ _ a b => Subtype.ext (Option.some.inj (a.symm.trans b))) (fun z z' => ⟨(Equiv.swap z.1 z'.1 ∘ ·), (Equiv.injective _).comp_left, fun ω a => by
    rw [← List.map_ofFn, List.find?_map, show _ ∘ _ = fun c => decide (c ∈ Zs) from funext fun c => by
      simp only [Function.comp, Equiv.swap_apply_def]; split_ifs <;> simp [*], a]; simp⟩) p
/-- X.many (n + 1) is the first draw followed by X.many n from the next state -/
theorem many_cons (p : X α) (n x) : (X.many (n + 1) p x).1.toList = (p x).1 :: (X.many n p (p x).2).1.toList := by
  simp only [X.many, Array.mapM_eq_mapM_toList, Array.toList_range, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]; rfl
theorem many_ofFn [Inhabited α] (p : X α) (n x) : (X.many n p x).1.toList = List.ofFn fun i : Fin n => (X.many n p x).1[i.1]! :=
  List.ext_getElem (by simp [many_size]) fun i a _ => by simp [getElem!_pos (X.many n p x).1 i a]
variable [DecidableEq α]
def sel (q : ℕ) (a : Finset α) (y : Option α) : Finset α := if #a = q then a else y.elim a (insert · a)
theorem sel_full {q} {a : Finset α} (h : #a = q) : ∀ l : List _, l.foldl (sel q) a = a
  | [] => rfl
  | _ :: l => by rw [List.foldl_cons, sel, if_pos h, sel_full h l]
theorem sel_map {q} {σ : α → α} (i : σ.Injective) : ∀ (l : List _) a, (l.map (Option.map σ)).foldl (sel q) (image σ a) = image σ (l.foldl (sel q) a)
  | [], _ => rfl
  | y :: l, a => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← sel_map i l]; congr 1
    rw [sel, sel, card_image_of_injective _ i]; split; exacts [rfl, by cases y <;> simp]
theorem Pr_sel [Fintype C] {D : Finset α} {v : C → Option α} (i : ∀ c c' x, v c = some x → v c' = some x → c = c') (o : ∀ x, x ∈ D ↔ ∃ c, v c = some x) (N q)
    (p : powersetCard q D → Prop) : Pr (fun ω : Fin N → C => ∃ Q : powersetCard q D, (List.ofFn (v ∘ ω)).foldl (sel q) ∅ = Q.1 ∧ p Q) ≤ Pr p := by
  classical
  refine Pr_sym (d := fun ω (Q : powersetCard q D) => (List.ofFn (v ∘ ω)).foldl (sel q) ∅ = Q.1) (fun _ _ _ a b => Subtype.ext (a.symm.trans b)) ?_ p
  rintro ⟨Q, m⟩ ⟨Q', m'⟩; dsimp only
  rw [mem_powersetCard] at m m'
  obtain ⟨s, e⟩ := Equiv.Perm.exists_map_finset_eq (Q.subtype (· ∈ D)) (Q'.subtype (· ∈ D)) (by simp [filter_true_of_mem m.1, filter_true_of_mem m'.1, m.2, m'.2])
  let σ := Equiv.Perm.ofSubtype s
  have t : ∀ c, ∃ c', v c' = (v c).map σ ∧ (v c = none → c' = c) := fun c => by
    rcases y : v c with _ | x; · exact ⟨c, y, fun _ => rfl⟩
    exact ((o _).1 ((s.ofSubtype_apply_mem_iff_mem x).2 ((o x).2 ⟨c, y⟩))).imp fun _ a => ⟨a, nofun⟩
  choose τ t1 t2 using t
  refine ⟨(τ ∘ ·), Function.Injective.comp_left fun c c' z => ?_, fun ω a => ?_⟩
  · have := Option.map_injective σ.injective ((t1 c).symm.trans (z ▸ t1 c'))
    rcases y : v c with _ | x; exacts [(t2 c y).symm.trans (z.trans (t2 c' (this ▸ y))), i _ _ x y (this ▸ y)]
  · rw [show v ∘ τ ∘ ω = Option.map σ ∘ v ∘ ω from funext fun _ => t1 _, ← List.map_ofFn]
    refine (sel_map σ.injective _ ∅).trans (a ▸ eq_of_subset_of_card_le (image_subset_iff.2 fun x y => ?_) (by rw [card_image_of_injective _ σ.injective, m.2, m'.2]))
    rw [s.ofSubtype_apply_of_mem (m.1 y)]; exact mem_subtype.1 (e ▸ mem_map_of_mem _ (mem_subtype.2 y))
theorem pick_sel {n q} {pt : ℕ → α} (i : Set.InjOn pt (Set.Iio n)) : ∀ f a x, a.Nodup → (∀ y ∈ a, y < n) → image pt (X.pick n q f a x).1.toFinset =
    ((X.many f X.u64 x).1.toList.map fun u => let y := u.toNat % 2 ^ (n.log2 + 1); if y < n then some (pt y) else none).foldl (sel q) (image pt a.toFinset)
  | 0, _, _, _, _ => by rw [many_zero]; rfl
  | f + 1, a, x, u, w => by
    have c : #(image pt a.toFinset) = a.length := (card_image_of_injOn (i.mono fun y m => w y (by simpa using m))).trans (List.toFinset_card_of_nodup u)
    rw [X.pick]; split
    · exact (sel_full (c.trans ‹_›) _).symm
    rw [many_cons, List.map_cons, List.foldl_cons, sel, c, if_neg ‹_›]
    change image pt ((fun y => X.pick n q f (if y < n ∧ y ∉ a then y :: a else a) (X.u64 x).2) ((X.u64 x).1.toNat % 2 ^ (n.log2 + 1))).1.toFinset = _
    dsimp only; generalize (X.u64 x).1.toNat % _ = y
    refine (pick_sel i f _ _ (by split <;> simp [*]) (by split <;> simp_all)).trans ?_
    congr 1; by_cases l : y < n <;> by_cases m : y ∈ a <;> simp [l, m]
    exact (insert_eq_of_mem (mem_image_of_mem _ (List.mem_toFinset.2 m))).symm
/-- the positions are a uniform q-subset, or fewer -/
theorem draw_pr {n q} (h : n < 2 ^ 64) {pt : ℕ → α} (i : Set.InjOn pt (Set.Iio n)) (p : powersetCard q (image pt (range n)) → Prop) :
    Pr (fun c : Co => ∃ Q, image pt (X.draw n q c.xof).1.toList.toFinset = Q.1 ∧ p Q) ≤ Pr p := by
  obtain ⟨k, hk⟩ : ∃ k, k = n.log2 + 1 := ⟨_, rfl⟩
  have l : k ≤ 64 := by rcases n.eq_zero_or_pos with rfl | z; exacts [by simp [hk], hk ▸ (Nat.log2_lt z.ne').2 h]
  let g := fun b : Fin k → Bool => ob (fun j => if h : j < k then b ⟨j, h⟩ else false) 0 k
  have g1 : ∀ b (j : Fin k), (g b).testBit j = b j := fun b j => (ob_bit _ _ _ _ j.2).trans (by simp)
  have g2 : ∀ u : ℕ, g (fun j => u.testBit j.1) = u % 2 ^ k := fun u => Nat.eq_of_testBit_eq fun j => by
    by_cases e : j < k
    exacts [(g1 (fun j => u.testBit j.1) ⟨j, e⟩).trans (by simp [e]), by rw [Nat.testBit_lt_two_pow ((ob_lt' ..).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp [e]]
  obtain ⟨N, hN⟩ : ∃ N, N = 9999 := ⟨_, rfl⟩
  have := ((uni_u64.comp (q := X.u64) (e := fun a (j : Fin k) => a.toNat.testBit j) le_rfl (Fin.castLE_injective l) fun _ => ⟨rfl, fun _ => rfl⟩).many N).pr (by omega)
  refine le_trans ?_ ((this _).trans ((Pr_equiv (Equiv.curry ..) _).le.trans
    (Pr_sel (v := fun b => if g b < n then some (pt (g b)) else none) (fun b b' x u v => ?_) (fun x => ?_) N q p)))
  · refine Pr_mono fun c ⟨Q, a, b⟩ => ?_
    refine ⟨Q, .trans ?_ a, b⟩
    rw [X.draw, ← hN]; refine .trans ?_ ((pick_sel i N [] c.xof .nil nofun).symm.trans (congrArg _ (List.toFinset_eq_of_perm _ _ (List.mergeSort_perm ..).symm)))
    rw [many_ofFn, List.map_ofFn, ← hk]; exact congrArg (List.foldl _ _ <| List.ofFn ·) (funext fun j => congrArg (fun y => if y < n then some (pt y) else none) (g2 (X.many N X.u64 c.xof).1[j.1]!.toNat))
  · split_ifs at u v with s t; exact funext fun j => by rw [← g1 b, ← g1 b', i s t (Option.some.inj (u.trans v.symm))]
  · simp only [mem_image, mem_range, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun ⟨y, a⟩ => ⟨fun j => y.testBit j.1, by rwa [g2, Nat.mod_eq_of_lt (a.1.trans (hk ▸ Nat.lt_log2_self))]⟩, fun ⟨_, a⟩ => ⟨_, a⟩⟩
end TerminalVerifier
#print axioms TerminalVerifier.Pr_first
#print axioms TerminalVerifier.draw_pr
