import TowerProofs.OneLiveLane
import TowerProofs.ShakeLeafHalfWeight
/-! PLACING for leaves (order-free). Any menu of layouts with different cids: a step names tops only in the layout whose cid it chains to, so an old entry bars one digest. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.FamilyFormats
open TowerField Rows BlakeCipher BlakeCompression
attribute [-instance] instDecidableEqD
variable (π : Par) {ι : Type} (cid : ι → Rows.D) (hd : ι → ℕ) (Bad : ι → Log St (Cell π) → St × Cell π → Prop)
abbrev al (j : ι) : Par := π.alt {cid j} (hd j)
@[irreducible] noncomputable def lane (D : Finset (St × Cell π)) (z : St) : ℕ := if h : ∃ j L, Tx π (· ∈ D) (cid j) L z then hd h.choose else 0
noncomputable def fb (h : ℕ) (x : St) (e : St × Cell π) : Finset Rows.D := (sig (π.alt ∅ h)).forb ((sig π).cls x) e
theorem fb_card (h x e) : #(fb π h x e) ≤ 1 := (wt (π.alt ∅ h)).hw ((sig π).cls x) e
noncomputable def LM (D : Finset (St × Cell π)) (x : St) : Finset Rows.D := D.biUnion fun e => fb π (lane π cid hd D e.1) x e
def Own (B : Log St (Cell π)) (e : St × Cell π) : Prop := ∃ j, Bad j ((sig (al π cid hd j)).Reach B ((sig (al π cid hd j)).W e.1)) e
def NM (B : Log St (Cell π)) (e : St × Cell π) : Prop := ¬ (sig π).Col B ∧ Own π cid hd Bad B e
def RM (D : Finset (St × Cell π)) : Prop := ∃ e ∈ D, (sig π).Col (· ∈ D) ∨ Own π cid hd Bad (· ∈ D) e
noncomputable def twoS (hJ : π.J + 1 ≤ 2 ^ 16) (S : St → Prop) : (pw π hJ).Two St (St ⊕ St) := { two π hJ with sq := fun z y => if S z then .inl (seed π (dig π z (y 0)) 0) else .inr z }
/-- The ideal model: a uniform permutation, both ways; the steps in S are shown with their seeds. S = IsStep is FamilyFormats.ideal -/
@[reducible] noncomputable def wS (hJ : π.J + 1 ≤ 2 ^ 16) (S : St → Prop) := (twoS π hJ S).ideal
theorem wS_all (hJ) : wS π hJ (IsStep π) = ideal π hJ := rfl
variable {π cid hd Bad}
theorem primS {hJ S ω B z y} (h : ∀ e, B e → (wS π hJ S).Gr ω e) (m : prim π B (z, y)) : y = ω none z := by
  obtain ⟨e, m, a, b⟩ := m; rw [← cell_own π hJ, ← a]; exact b.symm.trans (congrFun (congrArg Prod.fst (h e m)).symm _)
theorem Ex.accS {hJ S n0 α} {N : KFm π} (hS : ∀ z, IsStep π z → jj π z = n0 → S z) {C ω} (g : ∀ e, C e → (wS π hJ S).Gr ω e) {f} {p : IOP St (Cell0 π) (List K) α} {st zs rts a} (h : Ex (prim π C) N f p st zs rts a) : ∀ L pre, Loc n0 p zs.length → rts = roots pre →
    (∀ d, st = some d → (∀ z, IsStep π z → jj π z = zs.length → d4 z 0 = d → Tx π C (N.cid f) L z) ∧ ∀ L' z, N.items f [] (L ++ L') z = pre ++ N.items f zs L' z) →
    ∃ suf, N.fmt.Acc C f (up p) pre suf a := by
  induction h with
  | ret => exact fun _ _ _ _ _ => ⟨[], .ret⟩
  | free m _ ih => exact fun L pre l t _ => have ⟨suf, c⟩ := ih L (pre ++ [.msg m]) (l m) (by simp [t, roots_append, roots]) nofun; ⟨.msg m :: suf, .send c⟩
  | read m q k o _ ih => exact fun L pre l t i => have ⟨suf, c⟩ := ih L pre (l _) t i; ⟨suf, .read (t ▸ m) (by simpa [KFm.rd, q, k, Option.filter] using o.reads) c⟩
  | @step n k n' n'' k' zs rts a z y s j m e _ ih =>
    intro L pre l t i
    obtain ⟨i1, i2⟩ := i _ rfl
    replace m := ent s.1 m; obtain ⟨c, m, rfl⟩ := m
    have l : Loc n0 (.coin n' k') zs.length := by have := l z; rw [e] at this; split at this <;> exact this
    have ch : N.fmt.Chain C f (pre ++ N.seg f zs z) z := ⟨L, i1 z s j rfl, by simpa [KFm.items] using (i2 [] z).symm⟩
    have kc : k' (c.1 0, fun q => ω none (seed π (dig π z (c.1 0)) q)) = k' (rdc c) := by
      by_cases o : zs.length = n0; swap; exact l.1 o _ _ rfl
      refine congrArg k' (Prod.ext rfl (funext fun q => ?_))
      obtain ⟨a1, a2, -, a4⟩ := seed_spec π (dig π z (c.1 0)) (j := q) (by omega)
      have u := cell_own π hJ ω (seed π (dig π z (c.1 0)) q)
      rw [show own π _ = (seed π (dig π z (c.1 0)) 0, q) from (dif_pos ⟨a1, a2.trans_lt q.2⟩).trans (Prod.ext a4 (Fin.ext a2))] at u
      obtain rfl : (twoS π hJ S).fw ω z = c := g _ m
      exact u.symm.trans (congrArg (fun x => (pw π hJ).fw ω x q) (if_pos (hS _ s (j.trans o))).symm)
    obtain ⟨suf, x⟩ := ih (c.1 0, fun q => ω none (seed π (dig π z (c.1 0)) q)) ⟨rfl, fun q y' u => (primS g u).symm⟩ (L ++ [(z, c)]) (pre ++ N.seg f zs z ++ [.coin c]) (by simpa using l.2 _)
      (by unfold KFm.seg; split <;> simp [t, roots_append, roots]) (by
        rintro _ ⟨⟩
        exact ⟨fun u su ju du => .more su (by simpa [j] using ju.symm) m du.symm (i1 z s j rfl), fun L' z' => by rw [List.append_assoc, i2]; simp [KFm.items]⟩)
    rw [kc] at x
    unfold KFm.seg at ch x
    split_ifs at e ch x
    · exact ⟨.msg z :: .root (zs ++ [z]) :: .coin c :: suf, .send (by rw [e]; exact .commit (.coin (by simpa using ch) m (by simpa using x)))⟩
    · exact ⟨.msg z :: .coin c :: suf, .send (by rw [e]; exact .coin ch m x)⟩
variable {D : Finset (St × Cell π)} {n : St × Cell π}
theorem win_alt {C C' h h' u z} (a : kind π u = 1 → kind π z ≠ 1 → h = h') : (sig (π.alt C h)).win u ((sig π).cls z) = (sig (π.alt C' h')).win u ((sig π).cls z) := by
  show (sig (π.alt C h)).win u (if Wf π z then .inl (cl π z) else .inr z) = (sig (π.alt C' h')).win u (if Wf π z then .inl (cl π z) else .inr z)
  split; swap; rfl
  refine congrArg (fun o : Option ℕ => (o.map fun o => d4 u (4 * o)).toFinset) (if_congr Iff.rfl rfl (if_ctx_congr Iff.rfl (fun x => ?_) fun _ => rfl))
  rw [a x.1 (by have : kind π z = 2 ∨ kind π z = 3 := x.2; omega)]; rfl
theorem rb_rm {j} (r : (sig (al π cid hd j)).Rb (Bad j) D) : RM π cid hd Bad D := r.elim (fun c => have ⟨e, _, m, _⟩ := c; ⟨e, m, .inl c⟩) fun ⟨e, m, b⟩ => ⟨e, m, .inr ⟨j, b⟩⟩
variable (inj : Function.Injective cid) (g : (sig π).dg n ∉ LM π cid hd D n.1)
section
include g
theorem col_m (h : (sig π).Col (· ∈ insert n D)) : (sig π).Col (· ∈ D) := by
  have nc : ∀ u ∈ D, (sig π).cls u.1 = (sig π).cls n.1 → (sig π).dg u ≠ (sig π).dg n := fun u hu t v => g (mem_biUnion.2 ⟨u, hu, mem_union_left _ ((if_pos t).symm ▸ mem_singleton.2 v.symm)⟩)
  obtain ⟨e, e', he, he', ne, t, v⟩ := h
  rcases mem_insert.mp he with rfl | h1 <;> rcases mem_insert.mp he' with rfl | h2
  exacts [absurd rfl ne, absurd v.symm (nc _ h2 t.symm), absurd v (nc _ h1 t), ⟨e, e', h1, h2, ne, t, v⟩]
theorem no_m {C h v} (m : v ∈ insert n D) (a : kind π v.1 = 1 → kind π n.1 ≠ 1 → h = lane π cid hd D v.1) : ¬ (sig (π.alt C h)).W v.1 ((sig π).cls n.1) ((sig π).dg n) := fun w => by
  rcases mem_insert.1 m with rfl | m
  exacts [notMem_empty _ ((win_own (π.alt C h) v.1).subset w), g (mem_biUnion.2 ⟨v, m, mem_union_right _ ((win_alt a).subset w)⟩)]
theorem tx_old {c L z} (t : Tx π (· ∈ insert n D) c L z) : ∀ y, (z, y) ∈ insert n D → Tx π (· ∈ D) c L z := by
  induction t with
  | start a b c => exact fun _ _ => .start a b c
  | @more z e L a b m c t ih =>
    refine fun y u => .more a b ((mem_insert.1 m).resolve_left ?_) c (ih _ m)
    rintro rfl; refine no_m g (C := π.C0) (h := π.hd) u (fun _ k => (k t.step.2).elim) (show (sig π).W z _ _ from ?_)
    rw [cls_step t.step, c]; simp [Sig.W, off, a.2, b]
include inj
theorem reach_m (c : ¬ (sig π).Col (· ∈ D)) {j L e} (m : e ∈ insert n D) (t : Tx π (· ∈ insert n D) (cid j) L e.1) :
    (sig (al π cid hd j)).Reach (· ∈ insert n D) ((sig (al π cid hd j)).W e.1) = (sig (al π cid hd j)).Reach (· ∈ D) ((sig (al π cid hd j)).W e.1) := by
  let G := fun z => kind π z ≤ 3 ∧ (kind π z = 1 → ∃ L, Tx π (· ∈ D) (cid j) L z)
  have k : ∀ v ∈ insert n D, ∀ u ∈ insert n D, G v.1 → (sig (al π cid hd j)).W v.1 ((sig π).cls u.1) ((sig π).dg u) → u ∈ D ∧ G u.1 := fun v a u b x w => by
    have d : u ∈ D := (mem_insert.1 b).resolve_left (by
      rintro rfl; refine no_m g a (fun k _ => ?_) w
      obtain ⟨_, y⟩ := x.2 k; have p : ∃ j L, Tx π (· ∈ D) (cid j) L v.1 := ⟨_, _, y⟩
      rw [lane, dif_pos p]; exact congrArg hd (inj (y.uniq c p.choose_spec.choose_spec).1))
    have f : Wf π u.1 := by by_contra f; rw [show (sig π).cls u.1 = Sum.inr u.1 from if_neg f] at w; exact notMem_empty _ w
    refine ⟨d, f.1.2, fun s => ?_⟩
    rw [cls_step ⟨f, s⟩] at w
    have : (kind π v.1 = 1 ∧ jj π u.1 + 1 = jj π v.1 ∨ kind π v.1 = 4) ∧ d4 v.1 0 = (sig π).dg u := by simp [Sig.W, off] at w; exact w
    obtain ⟨p | p, q⟩ := this; swap; exact absurd x.1 (by omega)
    obtain ⟨_, y⟩ := x.2 p.1; generalize v.1 = z at *
    cases y with
    | start => omega
    | more _ i o r y => cases Sig.uniq c o d ((cls_step y.step).trans (by rw [cls_step ⟨f, s⟩, Nat.succ.inj (i.trans p.2.symm)])) (r.trans q); exact ⟨_, y⟩
  refine funext fun u => propext ⟨fun r => And.left (b := G u.1) ?_, fun r => r.mono fun _ => mem_insert_of_mem⟩
  induction r with
  | base a w => exact have y := k _ m _ a ⟨t.step.1.1.2, fun _ => ⟨_, tx_old g t _ m⟩⟩ w; ⟨.base y.1 w, y.2⟩
  | step r a w ih => exact have y := k _ r.mem _ a ih.2 w; ⟨.step ih.1 y.1 w, y.2⟩
end
variable (hb : ∀ j B e, Bad j B e → ∃ L, Tx π B (cid j) L e.1)
include inj hb
theorem st_m (D n) (g : (sig π).dg n ∉ LM π cid hd D n.1) : ∀ e ∈ insert n D, (sig π).Col (· ∈ insert n D) ∨ Own π cid hd Bad (· ∈ insert n D) e ↔ (sig π).Col (· ∈ D) ∨ Own π cid hd Bad (· ∈ D) e := fun e m => by
  by_cases c : (sig π).Col (· ∈ D); exact iff_of_true (.inl (c.mono fun _ => mem_insert_of_mem)) (.inl c)
  refine or_congr (iff_of_false (mt (col_m g) c) c) (exists_congr fun j => ⟨fun b => ?_, fun b => ?_⟩) <;> obtain ⟨_, t⟩ := hb _ _ _ b
  exacts [reach_m inj g c m (t.mono fun _ r => Sig.Reach.mem (σ := sig (al π cid hd j)) r) ▸ b, (reach_m inj g c m (t.mono fun _ r => mem_insert_of_mem (Sig.Reach.mem (σ := sig (al π cid hd j)) r))).symm ▸ b]
theorem evtM : Evt (sig π) (RM π cid hd Bad) (fun D => NM π cid hd Bad (· ∈ D)) (LM π cid hd) 1 0 where
  card D x := (card_biUnion_le_card_mul _ _ 1 fun e _ => fb_card π _ x e).trans (by omega)
  into D n g := by
    rintro ⟨e, m, b⟩; replace b := (st_m inj hb D n g e m).1 b; refine or_iff_not_imp_left.2 fun r => ?_
    have c : ¬ (sig π).Col (· ∈ D) := fun c => r ⟨_, c.choose_spec.choose_spec.1, .inl c⟩
    obtain rfl | m := mem_insert.1 m; exacts [⟨c, b.resolve_left c⟩, (r ⟨e, m, b⟩).elim]
  keep D n g := by rintro ⟨e, m, b⟩; exact ⟨e, mem_insert_of_mem m, (st_m inj hb D n g e (mem_insert_of_mem m)).2 b⟩
variable {δ : ℝ} (hB : ∀ j B x, (#{y | Bad j B (x, y)} : ℝ) ≤ δ * Fintype.card (Cell π))
include hB
theorem densM (e0 : 0 ≤ δ) (B x) : (#{y | NM π cid hd Bad B (x, y)} : ℝ) ≤ δ * Fintype.card (Cell π) := Fmt.card_of_ex e0 fun _ ⟨c, j, a⟩ => by
  refine le_trans (Fmt.card_mono fun y ⟨_, i, b⟩ => ?_) (hB j ((sig (al π cid hd j)).Reach B ((sig (al π cid hd j)).W x)) x)
  obtain ⟨_, t⟩ := hb _ _ _ a; obtain ⟨_, t'⟩ := hb _ _ _ b
  cases inj (Tx.uniq c (t'.mono fun _ r => Sig.Reach.mem (σ := sig (al π cid hd i)) r) (t.mono fun _ r => Sig.Reach.mem (σ := sig (al π cid hd j)) r)).1; exact b
omit inj hb hB in
theorem LM_none {z d} (s : ¬ Wf π z) (f : ∀ e ∈ D, e.1 ≠ z) : d ∉ LM π cid hd D z := fun m => have ⟨e, a, b⟩ := mem_biUnion.1 m
  L1_none (π.alt ∅ (lane π cid hd D e.1)) s f (mem_union_right _ (mem_biUnion.2 ⟨e, a, b⟩))
/-- bound on the probability of RM in wS, when two steps of S with one colour are not consecutive -/
theorem fineM (hJ : π.J + 1 ≤ 2 ^ 16) (k : π.kf = false) (he : 1 / 2 ^ 256 ≤ δ) (S : St → Prop) (hS : ∀ z, S z → IsStep π z) {C : Type} [Fintype C] [Nonempty C] (col : St → C) (hc : ∀ u z, S u → S z → col u = col z → jj π z + 1 ≠ jj π u)
    {D0 ω0} {Q : ℕ} {α} (A : OP (St ⊕ St) (St × Cell π) α) : let I := wS π hJ S
    ω0 ∈ I.con D0 → (∀ e ∈ D0, ¬ Wf π e.1) → #D0 + Q ≤ 2 ^ 130 → (∀ ω, (A.calls (I.ans ω)).length ≤ Q) → I.PrC D0 (fun ω => RM π cid hd Bad (I.log ω A D0)) ≤ ρ ^ 2 * (Q * δ + 1 / 2 ^ 256 * ((1 - 1 / (2 * Fintype.card C)) * (#D0 + Q) ^ 2)) := by
  intro I g o q0 hQ
  have e0 : (0 : ℝ) ≤ δ := le_trans (by positivity) he
  have w : ∀ B e, Own π cid hd Bad B e → Wf π e.1 := fun _ _ ⟨_, b⟩ => have ⟨_, t⟩ := hb _ _ _ b; t.step.1
  have sd := fun d => seed_spec π d (j := 0) (by omega)
  refine Pw.Two.hue _ col rho1 e0 (by positivity) (Wf π) (fun q => ?_) (fun D z n f => ?_) (fun D z c j f r => ?_) ?_ (by omega) A hQ
  · rcases q with z | y
    · exact .inl ⟨(own π z).1, fun _ => rfl⟩
    · refine .inr fun D hD => ?_
      have := (bun π).inv_set (rho_ok π hJ).1 (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).2 e0 (Wf π) (k := none) rfl y
        (le_trans (Fmt.card_mono fun x h => h.2 k) ((d4_density true _).trans (mul_le_mul_of_nonneg_right he (by positivity)))) D hD
      have e : (pw π hJ).con D = (bun π).ideal.con D := by ext; rw [Pw.mem_con, Ideal.mem_con]
      rw [e]
      refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) this
      obtain ⟨m, f, w⟩ := mf.mp m
      replace w : Wf π (own π ((ω none)⁻¹ y)).1 := w
      exact mf.mpr ⟨m, f, by rwa [own_wf π w] at w⟩
  · convert hue_dens (by positivity) (wt π).hp col (D := D) (fun e => fb π (lane π cid hd D e.1) z e ∪ if S z ∧ S e.1 then {(sig π).dg e} else ∅) (fun e _ => ?_) (densM inj hb hB e0 (· ∈ D) z) (E := fun c => RM π cid hd Bad (insert (z, c) D) ∨ (twoS π hJ S).Late D z c.1) fun c m => or_iff_not_imp_right.mpr fun g =>
      ((evtM inj hb).into D (z, c) (fun l => g ((mem_biUnion.1 l).imp fun _ x => ⟨x.1, mem_union_left _ x.2⟩)) (Or.resolve_right (a := RM π cid hd Bad (insert (z, c) D)) m fun l => g ?_)).resolve_left n
    · generalize lane π cid hd D e.1 = h; have a := fb_card π h z e
      split_ifs with s; swap
      · rw [union_empty]; exact ⟨by omega, fun _ => a⟩
      refine ⟨(card_union_le _ _).trans (add_le_add a (card_singleton _).le), fun c => (card_le_card (union_subset (union_subset ?_ ?_) Subset.rfl)).trans (card_singleton _).le⟩
      · split; exacts [Subset.rfl, empty_subset _]
      · have : off (π.alt ∅ h) e.1 (1, jj π z, 0) = none := by
          have : kind (π.alt ∅ h) e.1 = 1 := (hS _ s.2).2; have : jj π z + 1 ≠ jj (π.alt ∅ h) e.1 := hc _ _ s.2 s.1 c
          unfold off; simp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [cls_step (hS _ s.1)]; simp [this]
    simp only [Pw.Two.Late, twoS] at l; split_ifs at l with s
    · rcases l with l | ⟨e, m, l | l⟩
      · have := (sd (dig π z (c.1 0))).1; rw [Sum.inl.inj l, (hS _ s).2] at this; omega
      · refine ⟨e, m, mem_union_left _ (mem_union_right _ ?_)⟩
        rw [win_alt (C' := π.C0) (h' := π.hd) fun _ x => (x (hS _ s).2).elim, cls_step (hS _ s), ← Sum.inl.inj l]
        show _ ∈ (sig π).win _ _; simp [off, (sd _).1, (sd _).2.2.1]
      · split_ifs at l with t
        · exact ⟨e, m, mem_union_right _ (by rw [if_pos ⟨s, t⟩]; exact mem_singleton.mpr ((sd _).2.2.1.symm.trans ((congrArg (d4 · 0) (Sum.inl.inj l)).trans (sd _).2.2.1)))⟩
    · rcases l with l | ⟨e, m, l | l⟩
      · cases l
      · cases l
      · split_ifs at l; exact (f e m (Sum.inr.inj l).symm).elim
  · have s : ¬ Wf π z := j.elim id fun ⟨z', y, j⟩ w => by
      dsimp only [twoS] at j; split_ifs at j; swap; cases j
      have := w.1.2; rw [← Sum.inl.inj j, (sd _).1] at this; omega
    exact ((evtM inj hb).into D (z, c) (LM_none s f) r).resolve_right fun b => s (w _ _ b.2)
  · rintro ⟨e, m, ⟨e, e', m, m', n, c, _⟩ | b⟩; swap; exact o e m (w _ _ b)
    have u := Sum.inr.inj ((if_neg (o e m)).symm.trans (c.trans (if_neg (o e' m')))); have g := (Ideal.mem_con _).1 g; exact n (Prod.ext u ((g e m).symm.trans (u ▸ g e' m')))
#print axioms fineM
end TowerProofs.FamilyFormats
