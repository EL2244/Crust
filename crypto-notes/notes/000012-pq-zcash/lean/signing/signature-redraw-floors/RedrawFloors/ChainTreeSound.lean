import RedrawFloors.ChainFrame
import RedrawFloors.ChainFixedStatement
/-! Proposition 23 (i) and (ii). -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (Node pre pre_inj pre_succ pre_zero Balanced rdL_run rdL_depth)
variable {L h w c : ℕ} {K K' C V Y M S : Type} [Fintype K] [Fintype K'] [Fintype V] [Inhabited V]
  [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M] [Nonempty C]
variable (rV : Y → V) (rI : Y → Idx L h) (rD : Y → K' → Word c) (enc : V → K → Fin (w + 1))

def OpT (a : HP L h w c K K' M → Y) (ms : List M) : Pos L h w c K K' → Prop
  | .ch u s g i => ∃ (j : Fin L) (idx : Idx L h), u = pre j idx ∧ s = idx j ∧
      (enc (HV rV a (root (j + 1) idx)) g).rev ≤ i
  | .fs idx g n => ∃ m ∈ ms, rI (a (.ix m)) = idx ∧ rD (a (.dig m)) g = n
  | _ => False
abbrev all (idx : Idx L h) : Finset (Pos L h w c K K') :=
  univ.biUnion (fun j : Fin L => tree (pre j idx)) ∪ fors idx
def Opd (idx : Idx L h) (d : K' → Word c) (H : Pos L h w c K K' → V) (p : Pos L h w c K K') : Prop :=
  p ∈ all idx ∧ (pub p ∨ (∃ g, p = .fs idx g (d g)) ∨
    ∃ (j : Fin L) (g : K) (i : _), (enc (H (root (j + 1) idx)) g).rev ≤ i ∧ p = .ch (pre j idx) (idx j) g i)
def Loc (out : V → Idx L h → (K' → Word c) → (Pos L h w c K K' → V) → S) : Prop :=
  ∀ R idx d val H, (∀ p, Opd enc idx d H p → val p = H p) → out R idx d val = out R idx d H
def sigT (out : V → Idx L h → (K' → Word c) → (Pos L h w c K K' → V) → S) (a : HP L h w c K K' M → Y) (m : M) : S :=
  out (rV (a (.salt m))) (rI (a (.ix m))) (rD (a (.dig m))) (HV rV a)
def SGT (i : Idx L h) (m : M) (q : HP L h w c K K' M) : Prop :=
  q = .salt m ∨ q = .ix m ∨ q = .dig m ∨ ∃ p ∈ all i, q = .n p

variable {rV rI rD enc}
section
omit [Fintype V] [Inhabited V] [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M] [Nonempty C]
omit [Fintype K] [Fintype K'] in
lemma root_pub (j) (idx : Idx L h) : pub (root j idx : Pos L h w c K K') := by
  unfold root; split_ifs <;> trivial
lemma in_tree {idx : Idx L h} (j : Fin L) {p : Pos L h w c K K'} (hp : p ∈ tree (pre j idx)) : p ∈ all idx :=
  mem_union_left _ (mem_biUnion.2 ⟨j, mem_univ _, hp⟩)
lemma root_all (j) (idx : Idx L h) : (root j idx : Pos L h w c K K') ∈ all idx := by
  unfold root; split_ifs with hj
  · exact in_tree ⟨j, hj⟩ (top_mem _)
  · exact mem_union_right _ (mem_fors.2 (Or.inr (Or.inr rfl)))
lemma all_closed {idx : Idx L h} : ∀ p ∈ (all idx : Finset (Pos L h w c K K')), ∀ q ∈ kids p, q ∈ all idx := by
  intro p hp q hq
  rcases mem_union.1 hp with hp | hp
  · obtain ⟨j, -, hp⟩ := mem_biUnion.1 hp
    exact in_tree j (tree_closed hp q hq)
  · exact mem_union_right _ (fors_closed hp q hq)
omit [Fintype K] [Fintype K'] in
lemma opT_ok : OpOk (OpT (M := M) (K := K) rV rI rD enc) where
  sm a b ms h1 h2 p := by
    have : ∀ j idx, HV rV b (root j idx) = HV rV a (root j idx) := fun j idx =>
      congrArg rV (h1 _ (root_pub j idx))
    cases p with
    | ch => simp only [OpT, this]
    | fs => exact exists_congr fun m => and_congr_right fun hm => by rw [(h2 m hm).1, (h2 m hm).2]
    | _ => rfl
  mono a ms m p H := by
    cases p with
    | fs => obtain ⟨m', h1, h2⟩ := H; exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩
    | _ => exact H
  up a ms u s g i := fun ⟨j, idx, h1, h2, h3⟩ => ⟨j, idx, h1, h2, h3.trans Fin.castSucc_lt_succ.le⟩

section opd
variable {idx : Idx L h} {d : K' → Word c} {H : Pos L h w c K K' → V}
lemma opd_root (j) : Opd enc idx d H (root j idx) := ⟨root_all _ _, Or.inl (root_pub _ _)⟩
lemma opd_fs (g) : Opd enc idx d H (.fs idx g (d g)) :=
  ⟨mem_union_right _ (mem_fors.2 (Or.inl ⟨_, _, rfl⟩)), Or.inr (Or.inl ⟨g, rfl⟩)⟩
lemma opd_fm (g) (i : Fin (c + 1)) (n) : Opd enc idx d H (.fm idx g i (cut i n)) :=
  ⟨mem_union_right _ (mem_fors.2 (Or.inr (Or.inl ⟨_, _, _, rfl⟩))), Or.inl trivial⟩
lemma opd_fsib (g) (i : Fin c) (n) : Opd enc idx d H (.fm idx g i.succ (sib i n)) := by
  rw [sib, cut_upd]; exact opd_fm g i.succ _
lemma opd_fr : Opd enc idx d H (.fr idx) :=
  ⟨mem_union_right _ (mem_fors.2 (Or.inr (Or.inr rfl))), Or.inl trivial⟩
lemma opd_mt (j : Fin L) (i : Fin (h + 1)) (n) : Opd enc idx d H (.mt (pre j idx) i (cut i n)) :=
  ⟨in_tree j (mem_tree.2 (Or.inr ⟨_, _, rfl⟩)), Or.inl trivial⟩
lemma opd_sib (j : Fin L) (i : Fin h) (n) : Opd enc idx d H (.mt (pre j idx) i.succ (sib i n)) := by
  rw [sib, cut_upd]; exact opd_mt j i.succ _
lemma opd_ch (j : Fin L) (g i) (hi : (enc (H (root (j + 1) idx)) g).rev ≤ i) :
    Opd enc idx d H (.ch (pre j idx) (idx j) g i) :=
  ⟨in_tree j (mem_tree.2 (Or.inl ⟨_, _, _, rfl⟩)), Or.inr (Or.inr ⟨j, g, i, hi, rfl⟩)⟩
end opd

lemma loc_opening : Loc (L := L) (h := h) (c := c) (K' := K') enc (opening enc) := fun R idx d val H e => by
  simp only [opening, e _ (opd_root _), e _ (opd_fs _), e _ (opd_fsib ..), e _ (opd_sib ..),
    e _ (opd_ch _ _ _ le_rfl)]
lemma loc_listing {lst : V → C → K × Fin (w + 1)} (hl : Lists enc lst) :
    Loc (L := L) (h := h) (c := c) (K' := K') enc (listing lst) := fun R idx d val H e => by
  simp only [listing, e _ (opd_root _), e _ (opd_fs _), e _ (opd_fsib ..), e _ (opd_sib ..), e _ (opd_fm ..),
    e _ (opd_mt ..), e _ opd_fr, fun j a => e _ (opd_ch j _ _ ((hl _ _ _).2 ⟨a, rfl⟩))]

lemma sigT_sm {out : V → Idx L h → (K' → Word c) → (Pos L h w c K K' → V) → S} (ho : Loc enc out)
    (a b : HP L h w c K K' M → Y) (ms m) (hm : m ∈ ms) (H : ∀ p, Kn (OpT rV rI rD enc) a ms p → b p = a p) :
    sigT rV rI rD out b m = sigT rV rI rD out a m := by
  rw [sigT, H (.salt m) hm, H (.ix m) hm, H (.dig m) hm]
  refine ho _ _ _ _ _ fun p hp => congrArg rV (H (.n p) ?_)
  rcases hp.2 with e | ⟨g, rfl⟩ | ⟨j, g, i, e, rfl⟩
  · exact Or.inl e
  · exact Or.inr ⟨m, hm, rfl, rfl⟩
  · exact Or.inr ⟨j, _, rfl, rfl, e⟩

/-- Under an honest root, the root below is honest. -/
lemma step (hA : Anti enc) {z z' a} {ms : List M} {f val r} {idx : Idx L h} (j : Fin L)
    (ht : val (root j idx) = HV rV a (root j idx))
    (fit : ∀ p ∈ path (pre j idx) (idx j) (enc r), val p = rV (f (.node p (inp z' val p))))
    (ok : ∀ p ∈ path (pre j idx) (idx j) (enc r),
      Ok rV rI (OpT rV rI rD enc) z a ms f (.node p (inp z' val p))) : r = HV rV a (root (j + 1) idx) := by
  refine hA _ _ fun g => ?_
  rw [root, if_pos j.2] at ht
  rcases level_ok ht fit ok g with e | ⟨j', idx', h1, h2, h3⟩
  · rw [e]; exact Fin.zero_le _
  obtain rfl := pre_inj h1
  have e := pre_succ h1 h2
  have : (root (j + 1) idx' : Pos L h w c K K') = root (j + 1) idx := by
    unfold root; split_ifs with hj
    · congr 1; funext i
      by_cases hi : (i : ℕ) < j + 1
      · simp only [pre, hi, if_true, e i hi]
      · simp only [pre, hi, if_false]
    · congr 1; funext i; exact (e i (by omega)).symm
  rw [this] at h3
  exact Fin.rev_le_rev.1 h3
end

omit [Fintype V] [Fintype M] [Nonempty M] [Fintype Y] [Nonempty Y] in
lemma sign_spec {out : V → Idx L h → (K' → Word c) → (Pos L h w c K K' → V) → S} (ho : Loc enc out)
    (z a) (f : Cell L h w c K K' V M → Y) (m) (hf : ∀ p, f (cell rV rI z a p) = a p) :
    (sign rV rI rD out (rV z) m).run f = sigT rV rI rD out a m ∧ ∀ x, x ∈ (sign rV rI rD out (rV z) m).calls f ↔
      x = cell rV rI z a (pos x) ∧ SGT (rI (a (.ix m))) m (pos x) := by
  obtain ⟨val, s, t⟩ := ev_hon (α := S) hf (all_closed (idx := rI (a (.ix m))))
  have e1 := hf (.salt m)
  have e2 := hf (.ix m)
  have e3 := hf (.dig m)
  simp only [cell] at e1 e2 e3
  simp only [sign, Q.run, Q.calls, e1, e2, e3, (t _).1, (t _).2, List.mem_cons, List.not_mem_nil, or_false, hon_iff]
  refine ⟨ho _ _ _ _ _ fun p hp => s p hp.1, fun x => ⟨?_, ?_⟩⟩
  · rintro (rfl | rfl | rfl | H)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨H.1, Or.inr (Or.inr (Or.inr H.2))⟩
  · rintro ⟨e, H | H | H | H⟩
    · rw [H] at e; exact Or.inl e
    · rw [H] at e; exact Or.inr (Or.inl e)
    · rw [H] at e; exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr ⟨e, H⟩))

omit [Fintype V] [Fintype M] [Nonempty M] [Fintype Y] [Nonempty Y] in
lemma sign_depth (out : V → Idx L h → (K' → Word c) → (Pos L h w c K K' → V) → S) (z) (m : M) :
    (sign rV rI rD out z m).Depth
      (3 + L * nodeCost h w (Fintype.card K) + keyCost c (Fintype.card K')) :=
  ⟨by omega, fun _ => ⟨by omega, fun _ => ⟨by omega, fun _ => (ev_depth _ _ (n := 0) _
    ((card_union_le _ _).trans (add_le_add (card_biUnion_le_card_mul _ _ _ fun _ _ => card_tree) card_fors))
    fun _ => by exact trivial).mono (by simp; omega)⟩⟩⟩

omit [Fintype V] [Fintype M] [Nonempty M] [Fintype Y] [Nonempty Y] in
lemma gen_depth (z : Y) : (gen (L := L) (h := h) (w := w) (c := c) (K := K) (K' := K') (M := M) rV z).Depth
    (nodeCost h w (Fintype.card K)) := ev_depth _ _ (n := 0) _ card_tree fun _ => by exact trivial

/-- The bound of the graph, under the conditions on the shape. -/
lemma bound_of {D r v : ℕ} (sh : Shape rV rI rD enc D r)
    (F : Graph.Frame (HP L h w c K K' M) (Cell L h w c K K' V M) V Y M (Idx L h) K' (Word c) V V S)
    (e1 : F.rV = rV) (e2 : F.rI = rI) (e3 : F.rD = rD) (e4 : ¬ F.once) (hv : ∀ k m s, (F.sc.Ver k m s).Depth v) :
    ∀ qs ≤ (2 ^ h) ^ (L - 1), F.sc.ForgeBound qs
      fun T => (T + v : ℕ) * (2 / Fintype.card V) + 1 / Fintype.card V := by
  intro qs hq
  refine F.forgeBound fun T lit A hA => (F.sound (r := r) (e1 ▸ sh.val) (e2 ▸ sh.idx) (e3 ▸ sh.dig)
    ⟨fun o => absurd o e4, hv⟩ qs T lit A hA).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_)
  · have p : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have : ((r : ℝ) / Fintype.card (Word c)) ^ Fintype.card K' ≤ 1 / Fintype.card V := by
      rw [div_pow, div_le_div_iff₀ (by simp) p, one_mul, mul_comm]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact_mod_cast sh.cover
    rw [Graph.cc, Graph.cv, max_eq_left this]; exact le_of_eq (by ring)
  · have p : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have ld := sh.load
    have lv := sh.level
    have hb : 0 < 2 ^ h := by positivity
    generalize 2 ^ h = b at *
    have h1 : b ^ L * qs.choose (r + 1) * Fintype.card V ≤ (b ^ L) ^ (r + 1) := by
      calc _ ≤ b ^ L * (b ^ (L - 1)) ^ (r + 1) * Fintype.card V := by
            gcongr; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hq _)
        _ = (b ^ (L - 1)) ^ (r + 1) * (Fintype.card V * b ^ L) := by ring
        _ ≤ (b ^ (L - 1)) ^ (r + 1) * b ^ (r + 1) := by
            gcongr; exact ld.trans (Nat.pow_le_pow_right hb (Nat.le_succ _))
        _ = _ := by rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel lv]
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [one_div_pow, mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) p, one_mul]
    exact_mod_cast h1
end Chain
end PlainSigFloors
