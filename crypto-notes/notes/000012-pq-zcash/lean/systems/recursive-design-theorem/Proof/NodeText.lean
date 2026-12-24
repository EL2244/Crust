import Proof.AcceptanceForm
/-! The node's text; AccModel. -/
set_option linter.deprecated false
namespace ReadStatement.NodeTexts
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider RecursiveGate RecursiveGate.RootCheck GenericNodeText Cn TowerProofs RecursiveVerifier.WholeMessageStep
open DerivationTables (ids)
open CompiledCircuits.FrameRows (v4)
variable {V : Validator} {fl : List ByteArray} {Y : Fl} {κ : W} {i : ℕ} {x : ByteArray} {y : Item} {v : Table} {f : ReadStatement.Cf} {z : Shown}
variable {ρ : Env} {C : NodeText.Cu → Prop} {G : RecursiveGate.Rg}
variable (x Y ρ C G i)
/-- slot j with the ids p: its verifier ran alone -/
def Kx (p : List ℕ × ℕ) (k : GenericNodeText.Kd) : Prop := let a := p.1.headD 0; let n := nvOf k.h.a; let r := ver x ((Sx.un (G.sh a)).getD (shU #[])) (dom a) p.2 n
  (k.j = p.2 ∧ k.m = GenericNodeText.hdr (dim G a) (1000 * p.2 + 1000) ∧ k.h = v4 (n - 4)) ∧ k.y = r.1.1 ∧ Sat ρ (fun _ => C) r.2
def Pre (t : Leaf.D Tm × List GenericNodeText.Kd) : Prop := let N := nd (tv x) G (fx x Y) i; let m := vk ρ (GenericNodeText.hdr (dim G i) 0)
  Hk ρ C N m (D4 ρ t.1) ∧ Forall₂ (fun p k => Kx x ρ C G p k ∧ ∃ s, s.ids = p.1 ∧ KidOk ρ C G i N s k) (G.kids i).zipIdx t.2 ∧ (G.key = D4 ρ (v4 2) → t.2 ≠ [] → G.Fold (WB ρ.c C) i (t.2.map (Kd.nm ρ (WB ρ.c C) G)) m)
variable {x Y ρ C G i}
attribute [local irreducible] shOf pre ver Wp in
theorem wp_pre (o : G.Ok) (s : szOk (tv x) G (fx x Y) i = true) : Wp ρ (fun _ => C) (pre (GenericNodeText.kh (tv x)) (hl (tv x) G i) (nd (tv x) G (fx x Y) i)) (Pre Y i x ρ C G) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, -, -, -, h8⟩ := nd_ok (ρ := ρ) (C := C) (tv_ok o) s; have hk : Kh ρ (fun _ => C) (WB ρ.c C) (GenericNodeText.kh (tv x)) := (hpO 99 (cs 0)).lf
  unfold pre Pre; generalize hN : nd _ _ _ _ = N at *
  wp wp_any _ with -, -; wp wp_any _ with -, -; wp wp_any _ with -, -; wp wp_any _ with -, -
  refine Wp.bind (wp_mp (Q := fun s k => Kx x ρ C G (s.1.ids, s.2) k ∧ KidOk ρ C G i N s.1 k) _ fun s m => .and ?_ (wp_kid hk h1 h5 (h8 _ (fst_mem_of_mem_zipIdx m)))) fun ks e => ?_
  · obtain ⟨s, j⟩ := s; obtain ⟨p, -, rfl⟩ := mem_map.1 (hN ▸ fst_mem_of_mem_zipIdx m :); unfold GenericNodeText.kid; dsimp only
    wp wp_any _ with -, -; wp wp_any _ with -, -; wp wp_any _ with -, -; wp wp_any _ with g, -; wp wp_any _ with -, -; wp wp_vf _ _ _ _ _ _ with u, ⟨⟨-, a⟩, b⟩; wp wp_any _ with -, -
    refine .pure ⟨⟨rfl, rfl, ?_⟩, b⟩; cases g; simp only [xs, Leaf.D.l, v4, cons_append, cons.injEq] at a; exact Leaf.D.ext a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
  wp Wp.ite (Φ := fun _ => ∀ u : Unit, G.key = D4 ρ (v4 2) ∧ ks ≠ [] → G.Fold (WB ρ.c C) i (ks.map (Kd.nm ρ (WB ρ.c C) G)) (vk ρ (GenericNodeText.hdr N.dm 0))) (fun c => (wp_any _).mono fun _ _ _ n => absurd (by rw [isEmpty_iff.1 c] at e; cases e; rfl) n.2)
    fun _ => wp_all fun _ n => wp_fold hk (fun t => fl_ok (hpO 99 t)) h1 h2 ⟨h3, h4⟩ n.2 n.1 fun x m => let ⟨j, q⟩ := getElem?_of_mem m; let ⟨_, _, b⟩ := f2get e.flip j x q; (b.2.2 n.1).2 with -, fd
  wp GenericNodeText.wp_hdr hk h3 0 with d, hd
  rw [← h1]; refine .pure ⟨hd, ?_, fun a b => fd () ⟨a, b⟩⟩
  rw [← hN, nd, zipIdx_map, forall₂_map_left_iff] at e; rw [← hN]; exact e.imp fun _ _ a => ⟨a.1, _, rfl, a.2⟩
attribute [local irreducible] verUL in
theorem ver_eq (w d j n) : ver x w d j n = let s := NodeText.sp w.s d; let L := lq w.l0; let l := w.ls.map lq
    (verUL (qU w) w.s.gf s L l (hpL (lit x 0, fun i => lit x (3 + i)) j (twP s (FrameRows.v (1000 * j + 1000 + 1)))) (stp (sgU (qU w) w.s.gf s L l)) (v4 2) (xs j n)).run { nv := n } := by
  unfold ver; exact congrFun (congrArg M.run rfl) _
theorem rg_kids : (Y.rg κ).kids = DerivationTables.kids (S := shpR) ∧ (Y.rg κ).key = RecursiveGate.cD (toD κ) := ⟨rfl, rfl⟩
attribute [local irreducible] shOf pre tv ver blk in
theorem txt_pre (κ) (h : ok Y = true) (m : i ∈ ids) (s : Sat ρ (fun _ => C) (txt x Y i).2) : Pre Y i x ρ C (Y.rg κ) (txt x Y i).1 := wp_pre (ok_rg h κ) (ok_id h κ x m).1.2.1 _ s
attribute [local irreducible] shOf pre tv ver blk Fl.rg Rg.np Rg.Dec Rg.Tru res
theorem us_v (l : List Tm) (c) : (us (l.map (·.v ρ)).toArray c).toBitVec = (gk l c).v ρ := by rw [v_gk]; simp [us, vk]
theorem blk1 (j u) : (blk j u).length = 1536 := by rw [blk, len_R]
theorem blk_len (l : List GenericNodeText.Kd) : (l.flatMap fun k => blk k.j k.y).length = 1536 * l.length := by simp [blk1, length_flatMap, map_const', mul_comm]
theorem blk_at {c k} (u : c < 1536) : ∀ {l : List GenericNodeText.Kd} {j}, l[j]? = some k → gk (l.flatMap fun k => blk k.j k.y) (1536 * j + c) = gk (blk k.j k.y) c
  | _ :: _, 0, e => by cases e; rw [mul_zero, zero_add]; exact getD_append _ _ _ _ (u.trans_eq (blk1 ..).symm)
  | _ :: l, j + 1, e => by rw [flatMap_cons, gk, getD_append_right _ _ _ _ (by rw [blk1]; omega), blk1, ← blk_at u (l := l) (j := j) e, show 1536 * (j + 1) + c - 1536 = 1536 * j + c by omega]; rfl
theorem blk_lo {j c u} (l : c < 192) : (gk (blk j u) c).v ρ = ρ.v (1000 * j + 1000 + c) := by rw [blk, gk, get_R, if_pos (by omega), if_pos l]; rfl
theorem hdr_at {o j} (l : j < 10 + 3 * (G.np i + 1)) : (vk ρ (GenericNodeText.hdr (dim G i) o)).getD j 0 = ρ.v (o + j) := by rw [vk, GenericNodeText.hdr, map_R, get_R, if_pos (by rwa [Rg.np] at l)]; rfl
/-- a slot's id, and its claims read off a block of values -/
theorem kid_res {p k s b N} (h : ok Y = true) (m : i ∈ ids) (u : p ∈ (DerivationTables.kids (S := shpR) i).zipIdx) : let G := Y.rg κ; let n := Kd.nm ρ (WB ρ.c C) G k; Kx x ρ C G p k → s.ids = p.1 → KidOk ρ C G i N s k → G.key = D4 ρ (v4 2) →
    (∀ c < 1536, (b c).toBitVec = (gk (blk k.j k.y) c).v ρ) → (n.id ∈ p.1 ∧ (b 0).toNat = n.id ∧ n.m.length = (dim G n.id).n) ∧ ((∀ t < 3, res Y n.id b t = 0) ↔ G.Dec n.id n.m ∧ G.Tru n) := by
  intro G n ⟨⟨a1, a2, _⟩, _⟩ e o ky t; have q : n.id ∈ p.1 := e ▸ o.1.2.2.1; have u := fst_mem_of_mem_zipIdx u; have r := (((lits_id i m).2 _ u).2 _ q).1
  have d : dim G (p.1.headD 0) = dim G n.id := (((nd_ok (ρ := ρ) (C := C) (tv_ok (ok_rg h κ)) (ok_id h κ x m).1.2.1).2.2.2.2 _ (mem_map_of_mem (rg_kids.1 ▸ u))).2 _ q).2.1
  have w : n.m = vk ρ (GenericNodeText.hdr (dim G n.id) (1000 * k.j + 1000)) := by rw [← d, a1, ← a2]; rfl
  have g : ∀ j < 10 + 3 * (G.np n.id + 1), (b j).toBitVec = n.m.getD j 0 := fun j l => by
    have := (ok_id h κ x r).1.2.2.2.2.2; have : j < 192 := by split at this <;> (simp only [G] at l; omega)
    rw [t _ (by omega), blk_lo this, w, hdr_at l]
  refine ⟨⟨q, congrArg (·.toNat) (g 0 (by omega)), by rw [w, vk, length_map]; exact len_R ..⟩, ?_⟩
  rw [← res_dec h r g, ← res_tru h r (o.2 ky).1 rfl rfl t]; simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and, and_assoc]
attribute [local irreducible] txt verUL shown lenOk said
theorem proof_sp {T : Vt} {C : Set Call} (h : ok Y = true) (m : num y 1 ∈ ids) (a : proof Y f κ y T (·.v ρ) = some z) (s : ∀ l, z.ctx.drop 3072 = said f l → ∀ u ∈ l, u ∈ C) : ∃ t, Sat ρ (fun _ u => ofCu u ∈ C) T.2 ∧
    (Y.rg κ).key.l = vk ρ (v4 2).l ∧ vk ρ (xs (num y 8) (num y 7)) = stm (y.getD · 0) ∧ lenOk (num y 1) (T.1.2.map (·.1.length)) ∧ z = shown (num y 1) (T.1.2.map fun u => (vk ρ u.1, ofD (NodeText.V4 ρ u.2.1))) t ∧
    ∀ B m h G, let n : Nm := ⟨m, h, G, vk ρ T.1.1.v1.l, vk ρ T.1.1.v2.l⟩; n.id = num y 1 → T.1.1.Ok ρ (Y.rg κ) B n → (Y.rg κ).Tru n := by
  obtain ⟨⟨c1, c2, c3, c4, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 a; rw [map_append] at c1; obtain ⟨c0, c1⟩ := append_inj c1 rfl
  exact ⟨_, ⟨fun t u => of_decide_eq_true (all_eq_true.1 c2 t u), fun c u => s _ shown_ctx _ (mem_map_of_mem u)⟩, (congrArg _ rg_kids.2).trans c0.symm, c1, c4, rfl,
    fun B _ _ _ d u => (res_tru h (d ▸ m) u rfl rfl fun _ _ => us_v ..).1 (by rw [d]; exact c3)⟩
theorem fold_iff {l N} (n : Noded V) (h : ok (dec fl) = true) (m : i ∈ ids) : let G := (dec fl).rg κ; let b := l.flatMap fun k => blk k.j k.y
    Forall₂ (fun p k => Kx x ρ C G p k ∧ ∃ s, s.ids = p.1 ∧ KidOk ρ C G i N s k) (G.kids i).zipIdx l → G.key = D4 ρ (v4 2) → b.map (·.v ρ) = ((y.drop 16).take b.length).map (·.toBitVec) →
    (V.sat fl ⟨y, ReadStatement.kd (66 + i), []⟩ ↔ ∀ k ∈ l, let n := Kd.nm ρ (WB ρ.c C) G k; G.Dec n.id n.m ∧ G.Tru n) := fun p ky c2 => by
  have t := fun r u k (w : l[r.2]? = some k) s a b c => kid_res (k := k) (s := s) (N := N) (x := x) (C := C) (b := fun c => y.getD (16 + 1536 * r.2 + c) 0) (p := r) h m u a b c ky fun c v => by
    have := (List.getElem?_eq_some_iff.1 w).1
    rw [← blk_at v w, v_gk, vk, c2, blk_len]; simp only [getD_eq_getElem?_getD, getElem?_map, getElem?_take, getElem?_drop, ← add_assoc]; rw [if_pos (by omega)]; cases y[16 + 1536 * r.2 + c]? <;> rfl
  have q := fun r (u : r ∈ zipIdx _ 0) j d => Nat.mod_eq_of_lt (((lits_id _ m).2 _ (fst_mem_of_mem_zipIdx u)).2 j d).2.1
  rw [rg_kids.1] at p; refine (sat_fold n h m).trans ⟨fun g k w => ?_, fun g r u => ?_⟩
  · obtain ⟨j, w⟩ := getElem?_of_mem w; obtain ⟨r, v, a, _, b, c⟩ := f2get p.flip j k w; have u := mem_of_getElem? v
    obtain ⟨⟨d1, d2, -⟩, d⟩ := t r u k (by rw [getElem?_zipIdx, Option.map_eq_some_iff] at v; obtain ⟨_, -, rfl⟩ := v; rwa [zero_add]) _ a b c
    have := g r u; dsimp only at this d2; rw [d2, q r u _ d1] at this; exact d.1 (this d1)
  obtain ⟨k, w, a, _, b, c⟩ := f2get p r.2 r (by rw [getElem?_zipIdx, mem_zipIdx_iff_getElem?.1 u, Option.map_some, zero_add]); obtain ⟨⟨d1, d2, -⟩, d⟩ := t r u k w _ a b c
  intro _ _; erw [d2, q r u _ d1]; exact d.2 (g _ (mem_of_getElem? w))
theorem fold_sp {T} {C : Set Call} (n : Noded V) (h : ok (dec fl) = true) (m : num y 1 ∈ ids) (a : fold (dec fl) f κ y T (·.v ρ) = some z) (s : ∀ l, z.ctx.drop 0 = said f l → ∀ u ∈ l, u ∈ C) : let G := (dec fl).rg κ; let i := num y 1; let B := WB ρ.c (ofCu · ∈ C)
    (Sat ρ (fun _ u => ofCu u ∈ C) T.2 → Pre (dec fl) i x ρ (ofCu · ∈ C) G T.1) → z.ds = [] ∧ ∃ ks m, Forall₂ (G.Kid B) (G.kids i) ks ∧ G.Fold B i ks m ∧ G.Dec i m ∧ ((∀ n ∈ ks, G.Dec n.id n.m ∧ G.Tru n) → V.sat fl ⟨y, z.kind, []⟩) := fun p => by
  obtain ⟨⟨c0, c1, c2, c3, c4⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 a; obtain ⟨-, p, q⟩ := p ⟨fun t u => of_decide_eq_true (all_eq_true.1 c3 t u), fun c u => s _ rfl _ (mem_map_of_mem u)⟩
  have ky : ((dec fl).rg κ).key = D4 ρ (v4 2) := by have g := fun j => congrArg (·.getD j 0) c1; exact rg_kids.2.trans <| congrArg RecursiveGate.cD (Leaf.D.ext (g 0) (g 1) (g 2) (g 3)).symm
  refine ⟨rfl, _, _, ?_, q ky c0, (res_dec h m fun j l => ((hdr_at l).trans (by rw [zero_add]; rfl)).symm).1 c4, fun g => (fold_iff n h m p ky c2).2 (forall_mem_map.1 g)⟩
  rw [← zipIdx_map_fst 0 (Rg.kids ..), forall₂_map_left_iff, forall₂_map_right_iff]
  exact p.imp fun _ _ ⟨_, _, e, ⟨_, ⟨_, a, b, c, _⟩, u, _⟩, z⟩ => ⟨e ▸ u, b ▸ c ▸ .nil a, (z ky).1.1.1, (z ky).1.1.2.1, rfl, rfl⟩
theorem accModel (n : Noded V) : AccModel V := fun f C κ fl y z hd ⟨o, _⟩ => by
  have s := fun l => on_said (l := l) o fun g k => acc_said ((n.1 _ _ _ _ hd).symm.trans k)
  obtain ⟨h, m, ⟨e, a⟩ | ⟨e, σ, a⟩⟩ := acc_sp ((n.1 _ _ _ _ hd).symm.trans (o f fun _ _ => rfl)) <;> refine ⟨ok_rg h κ, _, rg_ids ▸ m, ?_⟩
  · rw [if_pos e] at s; exact .inr (fold_sp n h m a s (txt_pre κ h m))
  rw [if_neg e] at s; rw [text, ver_eq] at a; obtain ⟨t, a⟩ := proof_sp h m a s
  refine .inl ⟨⟨[(y.getD 1 0).toBitVec, (y.getD 2 0).toBitVec], RecursiveGate.cD (toD (ReadStatement.w4 y 3)), [], [], []⟩, rfl, (ok_id h κ .empty m).1.1, ?_, fun _ => (sat_rows n h m κ).2⟩
  exact ⟨_, _, _, _, _, _, _, _, t, rfl, a⟩
#print axioms accModel
end ReadStatement.NodeTexts
