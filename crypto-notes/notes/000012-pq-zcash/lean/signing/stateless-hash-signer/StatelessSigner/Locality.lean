import StatelessSigner.CounterSkip
/-! Locality: a run and the four events read the table of the attacked key only where one signing
pass for each digest met would compute it. -/
open Finset BigOperators Classical
namespace HashSigs.Par
variable {Γ Val Out : Type} (π : Par Γ Val Out Val)
/-- The trees, digests and FORS trees that a signing pass for index I computes. -/
def reg (I : ℕ) : Addr Γ ⊕ Sec → Prop
  | .inl (.chain l α _ _) | .inl (.leaf0 l α) | .inr (.start l α _) => α / 2 ^ π.hs l = π.al I l
  | .inl (.node l j β) => β / 2 ^ (π.hs l - j) = π.al I l
  | .inl (.dg l α _) => α = π.al I (l + 1)
  | .inl (.fnode J ..) | .inl (.fkey J) | .inr (.fors J ..) => J = I
/-- Agreement on that region; counters after the first windowed one are left out. -/
def Agree (I : ℕ) (V : Addr Γ → Out) (S : Sec → Val) (V' : Addr Γ → Out) (S' : Sec → Val) : Prop :=
  (∀ T, π.ok T → π.reg I (.inl T) → ¬ π.skipA V T → V' T = V T) ∧ ∀ s, π.okS s → π.reg I (.inr s) → S' s = S s
def onPath (I : ℕ) (T : Addr Γ) : Prop :=
  π.ok T ∧ π.reg I (.inl T) ∧ ∀ l α i p, T = .chain l α i p → α = π.al I (l + 1)
variable {π} {I : ℕ} {V V' : Addr Γ → Out} {S S' : Sec → Val}
theorem reg_xc {l α} (i p) (h : α / 2 ^ π.hs l = π.al I l) : π.reg I (π.xc l α i p) := by
  unfold xc; split_ifs <;> exact h
theorem reg_kids {T c} (ho : π.ok T) (hT : π.reg I (.inl T)) (h : c ∈ π.kids T) : π.reg I c := by
  rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨J, i, _ | j, β⟩ | J
  · rw [List.mem_singleton.1 h]; exact reg_xc _ _ hT
  · obtain ⟨i, hi, rfl⟩ := π.mem_ends (List.mem_of_mem_take h); exact reg_xc _ _ hT
  · rcases List.mem_cons.1 h with rfl | h
    · exact hT
    · obtain ⟨i, hi, rfl⟩ := π.mem_ends (List.mem_of_mem_drop h); exact reg_xc _ _ hT
  · simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at h
    have e : π.hs l - j = π.hs l - (j + 1) + 1 := by have := ho.2.1; omega
    rcases h with rfl | rfl <;> refine Eq.trans ?_ hT <;>
      rw [e, pow_succ', ← Nat.div_div_eq_div_mul] <;> congr 1 <;> omega
  · rw [List.mem_singleton.1 h]; unfold root; split_ifs with g
    · simpa [reg] using hT
    · have : l + 1 = π.L := by have := ho.1; omega
      simpa [reg, this, al] using hT
  · rw [List.mem_singleton.1 h]; exact hT
  · simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact hT
  · simp only [kids, List.mem_map] at h
    obtain ⟨i, _, rfl⟩ := h; exact hT
theorem not_skip {T : Addr Γ} (h : ¬ isdg T) : ¬ π.skipA V T := by
  rcases T with _ | _ | _ | _ | _ | _ <;> first | exact id | exact absurd ⟨_, _, _, rfl⟩ h
theorem cell_loc (h : π.Agree I V S V' S') {c} (a : π.okC c) (b : π.reg I c) (d : ∀ T, c = .inl T → ¬ isdg T) :
    π.graph.cell V' S' c = π.graph.cell V S c := by
  rcases c with T | s
  · exact congrArg π.tr (h.1 T a b (not_skip (d T rfl)))
  · exact h.2 s a b
theorem msg_loc (h : π.Agree I V S V' S') {T} (a : π.ok T) (b : π.reg I (.inl T)) :
    π.graph.msg V' S' T = π.graph.msg V S T :=
  π.graph.msg_congr fun c hc => cell_loc h (π.ok_kids a hc) (reg_kids a b hc)
    (by rintro T' rfl; exact (π.kid_facts a hc).2.1)
/-- The table on the region needs the secrets of the region only. -/
theorem tab_loc (h) (hS : ∀ s, π.okS s → π.reg I (.inr s) → S' s = S s) (T) (a : π.ok T) (b : π.reg I (.inl T)) :
    π.graph.tab h S' T = π.graph.tab h S T := by
  induction' hr : π.graph.rank T using Nat.strong_induction_on with r ih generalizing T
  rw [Graph.tab_eq, Graph.tab_eq _ h S]; congr 1
  apply Graph.msg_congr
  rintro (c | c) hc
  · exact congrArg π.tr (ih _ (hr ▸ π.graph.rank_lt _ _ hc) c (π.ok_kids a hc) (reg_kids a b hc) rfl)
  · exact hS c (π.ok_kids a hc) (reg_kids a b hc)
theorem gs_loc (h : π.Agree I V S V' S') {l} (a : l < π.L) (b : π.al I (l + 1) < 2 ^ π.cum (l + 1)) :
    π.gs V' l (π.al I (l + 1)) = π.gs V l (π.al I (l + 1)) ∧
    (∀ γ, π.gs V l (π.al I (l + 1)) = some γ → V' (.dg l (π.al I (l + 1)) γ) = V (.dg l (π.al I (l + 1)) γ)) ∧
    ∀ i, π.dgt V' l (π.al I (l + 1)) i = π.dgt V l (π.al I (l + 1)) i := by
  set α := π.al I (l + 1)
  have e : ∀ γ ∈ π.search, (∀ y, π.search.idxOf y < π.search.idxOf γ →
      π.win (π.dig (V (.dg l α y))) = false) → V' (.dg l α γ) = V (.dg l α γ) := by
    intro γ x y
    refine h.1 (.dg l α γ) ⟨a, b⟩ rfl ?_
    rintro (c | ⟨z, c, d⟩)
    · exact c x
    · rw [y z c] at d; cases d
  obtain ⟨x, y⟩ := find_first π.search fun γ => π.win (π.dig (V (.dg l α γ)))
  have g : π.gs V' l α = π.gs V l α := y _ fun x hx f => by rw [e x hx f]
  have k := fun γ (k : π.gs V l α = some γ) => e γ (List.mem_of_find?_eq_some k) (x γ k)
  refine ⟨g, k, fun i => ?_⟩
  unfold dgt; rw [g]
  cases q : π.gs V l α with
  | none => rfl
  | some γ => simp only; rw [k γ q]
theorem div_sib {x j n} (h : j < n) : sib (x / 2 ^ j) / 2 ^ (n - j) = x / 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + (m + 1) := ⟨n - j - 1, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add 2 j, ← Nat.div_div_eq_div_mul, pow_succ', ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  congr 1; generalize x / 2 ^ j = y; unfold sib; split_ifs <;> omega
theorem signT_loc {D} (h : π.Agree (π.idx D) V S V' S') : π.signT V' S' D = π.signT V S D := by
  have hI : π.idx D < 2 ^ π.cum π.L := π.idx_lt D
  have ha : ∀ l : Fin π.L, π.al (π.idx D) (l + 1) < 2 ^ π.cum (l + 1) := fun l => al_lt hI l.2
  have hg := fun l : Fin π.L => (gs_loc h l.2 (ha l)).1
  have hd := fun l : Fin π.L => (gs_loc h l.2 (ha l)).2.2
  unfold signT
  simp only [hg, hd]
  split_ifs with hc
  swap; · rfl
  congr 2
  · funext i; exact h.2 _ ⟨hI, i.2, π.lf_lt D i⟩ rfl
  · funext i j
    refine congrArg π.tr (h.1 _ ⟨hI, i.2, j.2.le, ?_⟩ rfl id)
    have := div_pow_lt (c := 0) (by simpa using π.lf_lt D i) j.2.le
    have e : π.a - j = π.a - j - 1 + 1 := by have := j.2; omega
    rw [Nat.zero_add, e] at this; rw [e]; exact sib_lt this
  · funext l i
    refine cell_loc h (π.ok_xc _ l.2 (ha l) i.2) (reg_xc _ _ (al_succ l.2)) fun T e => ?_
    rw [(π.xc_inl e.symm).2]; simp [isdg]
  · funext l j
    refine congrArg π.tr (h.1 _ ⟨l.2, j.2.le, ?_⟩ ((div_sib j.2).trans (al_succ l.2)) id)
    have := div_pow_lt (π.cum_succ l ▸ ha l) j.2.le
    have e : π.cum l + (π.hs l - j) = π.cum l + (π.hs l - j - 1) + 1 := by have := j.2; omega
    rw [e] at this ⊢; exact sib_lt this
theorem trace_on (h σ D) : ∀ e ∈ π.trace h σ D, π.onPath (π.idx D) e.1 := by
  have hI : π.idx D < 2 ^ π.cum π.L := π.idx_lt D
  have wk : ∀ l α i p z, ∀ e ∈ π.walkT h l α i p z, ∃ q < p, e.1 = .chain l α i q := by
    intro l α i p
    induction p with
    | zero => intro z e he; cases he
    | succ p ih =>
      intro z e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨p, by omega, rfl⟩
      · obtain ⟨q, a, b⟩ := ih _ e he; exact ⟨q, by omega, b⟩
  have up : ∀ l ≤ π.L, ∀ o, ∀ e ∈ π.upT h σ l (π.al (π.idx D) l) o, π.onPath (π.idx D) e.1 := by
    intro l
    induction l with
    | zero => intro _ _ e he; cases he
    | succ l ih =>
      intro hl o e he
      have a := al_lt hI hl
      have b := al_succ (π := π) (I := π.idx D) hl
      simp only [upT, layerT, climbT, b, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_range, List.mem_map] at he
      rcases he with rfl | (⟨i, hi, he⟩ | rfl | rfl | ⟨j, hj, rfl⟩) | he
      · exact ⟨⟨hl, a⟩, rfl, by simp⟩
      · obtain ⟨q, c, d⟩ := wk _ _ _ _ _ e he
        rw [d]; exact ⟨⟨hl, a, hi, c.trans_le (π.digit_le _ _)⟩, b, by rintro _ _ _ _ ⟨⟩; rfl⟩
      · exact ⟨⟨hl, a⟩, b, by simp⟩
      · exact ⟨⟨hl, Nat.zero_le _, π.cum_succ l ▸ a⟩, b, by simp⟩
      · refine ⟨⟨hl, hj, div_pow_lt (π.cum_succ l ▸ a) hj⟩, Eq.trans ?_ b, by simp⟩
        rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
      · exact ih (by omega) _ e he
  intro e he
  simp only [trace, forsT, climbT, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at he
  rcases he with (⟨i, hi, rfl | ⟨j, hj, rfl⟩⟩ | rfl) | he
  · exact ⟨⟨hI, hi, Nat.zero_le _, π.lf_lt D i⟩, rfl, by simp⟩
  · exact ⟨⟨hI, hi, hj, by simpa using div_pow_lt (c := 0) (by simpa using π.lf_lt D i) hj⟩, rfl, by simp⟩
  · exact ⟨hI, rfl, by simp⟩
  · have := up π.L le_rfl
    rw [show π.al (π.idx D) π.L = π.idx D by simp [al]] at this
    exact this _ e he
theorem at_on (h : π.Agree I V S V' S') {T} (g : π.onPath I T) :
    π.hit V' T = π.hit V T ∧ (π.hid V' (.inl T) ↔ π.hid V (.inl T)) ∧ ∀ c ∈ π.kids T, π.hid V' c ↔ π.hid V c := by
  obtain ⟨a, b, c⟩ := g
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · funext o
    rcases T with _ | _ | _ | ⟨l, α, γ⟩ | _ | _
    case dg =>
      obtain rfl : α = _ := b
      obtain ⟨x, y, -⟩ := gs_loc h a.1 a.2
      simp only [hit, x]
      exact propext (exists_congr fun γ => and_congr_right fun q => by rw [y γ q])
    all_goals simp only [hit, h.1 _ a b id]
  · rcases T with ⟨l, α, i, p⟩ | _ | _ | _ | _ | _ <;> try rfl
    obtain rfl := c _ _ _ _ rfl
    simp only [hid, (gs_loc h a.1 a.2.1).2.2]
  · by_cases q : π.hid V' k ∨ π.hid V k
    · rcases q.elim (π.hid_kid hk) (π.hid_kid hk) with ⟨l, α, i, p, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
      · obtain rfl := c _ _ _ _ rfl
        rw [π.hid_xc _ a.2.2.2, π.hid_xc _ a.2.2.2, (gs_loc h a.1 a.2.1).2.2]
      · rfl
    · tauto

variable {U Seed K P O M R C : Type} [Inhabited Γ] [Inhabited Val] (W : π.Wide) (F : Fns π Seed K P O M R)
  (A : Forger π U Seed K P O M R C) (z : Γ)
local notation "Z" => setup W F A z
local notation "t" => π.ty U Seed K P O M R Unit
def AgreeM (D : Out) (κ κ' : MarkingChances.Mat t) : Prop :=
  π.Agree (π.idx D) ((Z).V κ.W ∘ π.code) (π.extS κ.S) ((Z).V κ'.W ∘ π.code) (π.extS κ'.S)
/-- Locality of the second stages and of the PRF distinguishers. -/
theorem local_events (u : U) (c : MarkingChances.Setup.Co t C) (κ κ' : MarkingChances.Mat t) (hp : κ'.p = κ.p)
    (hs : ∀ o m, asked ((Z).hU u c κ) (.sign u o m) →
      κ'.R (o, m) = κ.R (o, m) ∧ AgreeM W F A z ((Z).dg κ (κ.R (o, m)) m) κ κ')
    (hf : AgreeM W F A z (F.H8 ((Z).fs u c κ).1 ((Z).fs u c κ).2.1 ((Z).vk κ) ((Z).fm u c κ)) κ κ') :
    (Z).tr u c κ' = (Z).tr u c κ ∧ (Z).hitOut u c κ' = (Z).hitOut u c κ ∧ ((Z).Hit u c κ' ↔ (Z).Hit u c κ) ∧
    ((Z).Cover u c κ' ↔ (Z).Cover u c κ) ∧ ((Z).LeafEq u c κ' ↔ (Z).LeafEq u c κ) ∧
    (Z).chainAt ((Z).tr u c κ') κ'.p κ'.W = (Z).chainAt ((Z).tr u c κ) κ.p κ.W := by
  have hm : ∀ T : π.AdF, π.reg _ (.inl T.1) → (Z).msg κ'.W κ'.S T = (Z).msg κ.W κ.S T := fun T g =>
    (π.msg_val _ _ T).symm.trans ((msg_loc hf T.2 g).trans (π.msg_val _ _ T))
  have v : (Z).vk κ' = (Z).vk κ := by
    unfold MarkingChances.Setup.vk
    rw [hp, hm]
    have := al_lt (π := π) (π.idx_lt (F.H8 ((Z).fs u c κ).1 ((Z).fs u c κ).2.1 ((Z).vk κ) ((Z).fm u c κ)))
      (Nat.zero_le _)
    show 0 / _ = _
    rw [cum_zero] at this; rw [Nat.zero_div]; omega
  have d : (Z).dg κ' = (Z).dg κ := by funext r m; unfold MarkingChances.Setup.dg; rw [hp, v]
  have mp : ∀ κ, run (A.adv c.1) (fun _ q => down ((Z).ansU u c.2 κ q)) A.n = ((Z).hU u c κ).map (Prod.map id down) :=
    fun κ => run_map down (A.adv c.1) (fun _ => (Z).ansU u c.2 κ) _ A.n fun _ _ => rfl
  have e : ((Z).hU u c κ').map (Prod.map id down) = ((Z).hU u c κ).map (Prod.map id down) := by
    rw [← mp, ← mp]
    apply MarkingChances.run_congr
    rw [mp]
    rintro (x | ⟨x, o, m⟩ | x) hq <;> simp only [MarkingChances.Setup.ansU] <;> split_ifs with g <;> try rfl
    · simp only [MarkingChances.Setup.aPub, down, v, hp]
    · subst g
      obtain ⟨a, b⟩ := hs o m ((asked_map _ _ _).1 hq)
      simp only [MarkingChances.Setup.aSig, down, asm, a, d, hp]
      exact congrArg (fun y => GAns.sig (Option.map _ y))
        ((π.signT_view _ _ _).trans ((signT_loc b).trans (π.signT_view _ _ _).symm))
  have ea : asked ((Z).hU u c κ') = asked ((Z).hU u c κ) := by
    funext q; rw [← asked_map down, e, asked_map]
  have eo : (Z).out c.1 ((Z).hU u c κ') = (Z).out c.1 ((Z).hU u c κ) := congrArg (A.out c.1) e
  have et : (Z).tr u c κ' = (Z).tr u c κ := by unfold MarkingChances.Setup.tr MarkingChances.Setup.fm MarkingChances.Setup.fs; rw [eo, v]
  have op : (Z).opened u c κ' = (Z).opened u c κ := by
    funext s; unfold MarkingChances.Setup.opened; rw [ea, d]
    exact propext (exists₂_congr fun o m => and_congr_right fun q => by rw [(hs o m q).1])
  have on : ∀ x ∈ (Z).tr u c κ, π.onPath
      (π.idx (F.H8 ((Z).fs u c κ).1 ((Z).fs u c κ).2.1 ((Z).vk κ) ((Z).fm u c κ))) x.1.1 := by
    intro x hx
    obtain ⟨y, a, rfl⟩ := List.mem_map.1 hx
    have := trace_on _ _ _ y a
    show π.onPath _ (π.code y.1).1
    rw [π.code_ok this.1]; exact this
  have wv : ∀ x ∈ (Z).tr u c κ, ¬ isdg x.1.1 → κ'.W x.1 = κ.W x.1 := fun x hx g => by
    have := congrArg π.tr (hf.1 _ (on x hx).1 (on x hx).2.1 (not_skip g))
    simp only [Function.comp, code_val] at this
    exact (W.tr_lift _).symm.trans (this.trans (W.tr_lift _))
  have ih : (fun x => x ∈ (Z).tr u c κ ∧ (Z).isHit κ' x) = fun x => x ∈ (Z).tr u c κ ∧ (Z).isHit κ x := by
    funext x
    refine propext (and_congr_right fun hx => ?_)
    unfold MarkingChances.Setup.isHit MarkingChances.Setup.meets
    rw [hm _ (on x hx).2.1, hp]
    exact and_congr_left' (iff_of_eq (congrFun (at_on hf (on x hx)).1 _))
  refine ⟨et, ?_, ?_, ?_, ?_, ?_⟩
  · unfold MarkingChances.Setup.hitOut; rw [et, ih, hp]
  · unfold MarkingChances.Setup.Hit; rw [et]; exact iff_of_eq (congrArg Exists ih)
  · unfold MarkingChances.Setup.Cover MarkingChances.Setup.fm MarkingChances.Setup.fs; rw [ea, eo, d, op]
  · have : (Z).leafAt ((Z).tr u c κ) ((Z).opened u c κ) κ.p κ'.W =
        (Z).leafAt ((Z).tr u c κ) ((Z).opened u c κ) κ.p κ.W := by
      funext x
      refine propext (and_congr_right fun a => and_congr_right fun _ => and_congr_right fun b => ?_)
      rw [wv _ b ((isdg_setc _ z).not.1 ((Z).X.leaf_not4 _ a))]
    unfold MarkingChances.Setup.LeafEq MarkingChances.Setup.pickL
    rw [et, op, hp, this]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    obtain ⟨a, -, b, -⟩ := MarkingChances.Setup.pick_spec hx
    have := hm _ (on _ b).2.1
    rw [(Z).msg_leaf _ _ a, (Z).msg_leaf _ _ a] at this
    rw [(List.cons.inj this).1]
  · rw [et, hp]; funext x
    refine propext (and_congr_right fun a => ?_)
    obtain ⟨-, b, d⟩ := at_on hf (on _ a)
    have : (Z).A.chainEdge ((Z).V κ'.W) x.1 ↔ (Z).A.chainEdge ((Z).V κ.W) x.1 :=
      and_congr b.not (exists_congr fun k => and_congr_right fun g => and_congr_left' (d _ (π.mem_kidsF.1 g)))
    rw [this]
    refine and_congr_left fun g => ?_
    obtain ⟨-, k, g1, g2, -⟩ := g
    rw [wv _ a]
    rcases π.hid_kid (π.mem_kidsF.1 g1) g2 with ⟨_, _, _, _, q, _⟩ | ⟨_, _, _, q, _⟩ <;> simp [isdg, q]
/-- Honest material agrees on a region if the secrets of the region agree. -/
theorem agree_mat (D p S S' r r') (h : ∀ s : π.SecF, π.reg (π.idx D) (.inr s.1) → S' s = S s) :
    AgreeM W F A z D ((Z).mat p S r) ((Z).mat p S' r') := by
  have : ∀ s, π.okS s → π.reg (π.idx D) (.inr s) → π.extS S' s = π.extS S s := fun s a b => by
    simp only [extS, dif_pos a]; exact h ⟨s, a⟩ b
  refine ⟨fun T a b _ => ?_, this⟩
  simp only [Function.comp, π.code_ok a]
  exact congrArg (fun o => W.lift (π.tr o)) ((π.tab_val _ _ ⟨T, a⟩).symm.trans
    ((tab_loc _ this T a b).trans (π.tab_val _ _ ⟨T, a⟩)))
end HashSigs.Par
