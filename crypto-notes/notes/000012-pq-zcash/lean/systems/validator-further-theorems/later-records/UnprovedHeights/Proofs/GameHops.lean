import UnprovedHeights.Proofs.OtherInterface
import Authority.AuthorityProofs.StalePointHop
/-! The three hops of the game on any event of the output and the clean words. -/
open Classical Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core CallFormat
def Play.Ev {V : Validator} (D : Out V → (Str → Str → Prop) → Prop) {U T : ℕ} (P : Play V U) (ω : Tape T) : Prop :=
  ∃ x R, P.Ends ω x R ∧ D x fun Y m => ∃ u, Y = P.Y u ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ m
def Play.EvS {V : Validator} (D : Out V → (Str → Str → Prop) → Prop) {U : ℕ} (r : Coin) (Y : Fin U → Str) (o : Option (Out V)) (g : Log) (lg : List (ℕ × Str)) : Prop :=
  ∃ x R, (o = some x ∧ V.run x.c x.files r g x.bs = some R) ∧ D x fun y m => ∃ u, y = Y u ∧ (u.1, m) ∉ lg
theorem Play.ev_iff {V : Validator} {D} {U T : ℕ} (P : Play V U) (ω : Tape T) : let s := P.fin (.ofFn ω); P.Ev D (P.eff ω) ↔ EvS D P.r P.Y s.t.out s.g (s.ms.map fun z => (z.2.u, z.2.m)) := by
  have e : ∀ (u : Fin U) m, (∀ n, P.Marks (P.eff ω) n → n.u ≠ u ∨ n.m ≠ m) ↔ (u.1, m) ∉ (P.fin (.ofFn ω)).ms.map fun z => (z.2.u, z.2.m) := fun u m => by
    simp only [marks_iff, ofFn_eff, st_eff, List.mem_map, not_exists, not_and, Prod.forall, Prod.mk.injEq, forall_exists_index, ← imp_iff_not_or]
    exact forall_comm
  simp only [Ev, EvS, e, ends_iff]
section
open GhostCalls
attribute [local irreducible] press pre three dat
theorem ev01 (W : Warden) (D) (hW : ∀ g g' : Log, (∀ p, Own g p → g p = g' p) → ∀ c fl r bs, W.run c fl r g bs = W.run c fl r g' bs) :
    ∀ U (X : World W U), X.pr 0 (Play.Ev D) ≤ X.pr 1 (Play.Ev D) + 40 * (X.T + U + 1) ^ 2 / 2 ^ 256 := fun n X => by
  rw [X.pr_eq, X.pr_eq, ← Law.E_const (U Coin) (_ / _), ← Law.E_add]
  refine Law.E_mono _ fun r => ?_
  rw [relabel (ι := fun u => (.inl (.key u) : Nd n)) (fun _ _ e => Low.key.inj (Sum.inl.inj e)) (·.2.1) (fun b w => (b.1, w, b.2.2)) (fun _ _ => rfl) fun _ _ => rfl,
    ← Law.E_const (U (World.Keys n)) (_ / _), ← Law.E_add]
  refine Law.E_mono _ fun k => ?_
  rw [Law.E_comm, relabel (ι := (.inr : _ → Nd n)) Sum.inr_injective Luck.tk (fun b w => {b with tk := w}) (fun _ _ => rfl) (fun _ _ => rfl) fun σ =>
    (U (Tape X.T)).P fun ω => (X.play 1 r k σ).Ev D ((X.play 1 r k σ).eff ω), ← Law.E_const (U (Req n → Luck)) (_ / _), ← Law.E_add]
  refine Law.E_mono _ fun σ => ?_
  have u := fun h q (a b : List Str → (Nd n → Ans) → Q (Out W.1)) (x : ∀ y, Twin (fun u => (k u).1) (a y) (b y)) => show Twin (fun u => (k u).1)
      (fun Ψ => World.dv 0 W (fun u => ((k u).1, SealLevels.labW (Ψ (.inl (.key u))), (k u).2.2)) σ h q (a · Ψ))
      fun Φ => World.dv 1 W k (fun q => {σ q with tk := SealLevels.labW (Φ (.inr q))}) h q (b · Φ) by
    simp only [World.dv, World.Yn, Nat.ofNat_pos, Nat.one_lt_ofNat, if_true, press01 (L' := σ q) two_pos, press01 (L' := σ q) one_lt_two]
    exact .pre q fun _ => .bind _ x
  have := (Twin.bind (X.Z.play (·.u.elim0) .done) fun z => Twin.play (fun y => Twin.play (fun o => Twin.done ⟨y.1, y.2.1, o.1, o.2⟩) (u z.1) (y.2.2 r)) (u z.1)
    (z.2 (World.Yn 0 k))).hop X.T (E := fun o g ms => Play.EvS D r (World.Yn 0 k) o g (List.map (fun z : Pt × Mark => (z.2.u, z.2.m)) ms))
    fun _ _ _ _ e ⟨x, R, y, v⟩ => ⟨x, R, ⟨y.1, (hW _ _ e ..).trans y.2⟩, v⟩
  simp only [Play.ev_iff, Play.fin, World.play, World.all_eq]
  exact this.trans (add_le_add_right (by gcongr; norm_num) _)
end
variable {W : Warden} (D : Out W.1 → (Str → Str → Prop) → Prop)
namespace World
variable {U T : ℕ} (X : World W U) (r : Coin) (k : Keys U) (σ : Req U → Luck)
def Rv (s : Ms (Out W.1)) : Prop := Play.EvS D r (Yn 2 k) s.t.out s.g (s.ms.map fun z => (z.2.u.unpair.1, z.2.m))
theorem ev_F (b : Bool) (ω : Tape T) : let P := X.play (bif b then 3 else 2) r k σ
    P.Ev D (P.eff ω) ↔ World.Rv D r k ((List.ofFn ω).foldl (Ms.go fun m => bif b then m.put else none) (X.tre r k enc σ b).init) := by
  obtain ⟨a1, a2, a3⟩ := X.retag r k σ b (.ofFn ω)
  replace a3 := congrArg (List.map Prod.fst) a3
  simp only [List.map_map, Function.comp_def] at a3
  refine (Play.ev_iff _ ω).trans ?_
  rw [a1, a2, a3]; cases b <;> rfl
end World
theorem ev23 : ∀ U (X : World W U), X.pr 2 (Play.Ev D) ≤ X.pr 3 (Play.Ev D) + 2 * X.pr 3 Play.Shade + 40 * X.T ^ 2 / 2 ^ 256 := fun U X => by
  simp only [World.pr_eq]
  rw [← Law.E_const (Core.U Coin) (_ / _), ← Law.E_mul, ← Law.E_add, ← Law.E_add]
  refine Law.E_mono _ fun r => ?_
  rw [← Law.E_const (Core.U (World.Keys U)) (_ / _), ← Law.E_mul, ← Law.E_add, ← Law.E_add]
  refine Law.E_mono _ fun k => ?_
  let P : (Req U → Luck) → Play W.1 U := fun σ => {X.play 3 r k σ with t := X.tre r k enc σ true}
  let A := fun b σ (ω : Tape X.T) => ∃ q : Req U, Fst (enc · 0) q b (.ofFn ω) (X.tre r k enc σ true).init
  let E := fun σ ω => ((X.play 3 r k σ).Ev D ((X.play 3 r k σ).eff ω) ∨ A false σ ω ∨ A true σ ω) ∨ ¬ CleanLinks (P σ).ask0 ((P σ).eff ω)
  have j : Fintype (Req U × Fin 3 → Ans) := inferInstance
  refine le_trans (b := (Core.U _).E fun σ => (Core.U _).P (E σ)) ?_ ?_
  · rw [E_inv (s := fun z : (Req U → Luck) × (Req U × Fin 3 → Ans) => (fun q => {z.1 q with ans := fun i => z.2 (q, i)}, fun x => (z.1 x.1).ans x.2)) (fun _ => rfl)
      fun σ => (Core.U _).P (E σ)]
    refine Law.E_mono _ fun σ => ((Law.E_congr _ fun ω => congrArg ind (propext (X.ev_F D r k σ false ω))).trans (swap_tree (τ := X.tri k enc σ false) enc_inj (fun _ _ _ => rfl) X r _
      (fun s => ind (World.Rv D r k s)) _).symm).trans_le (Law.E_mono _ fun β => Law.P_mono _ fun ω h => by_contra fun n => ?_)
    simp only [E, A, not_or, not_not, not_exists] at n
    obtain ⟨a1, a2, a3⟩ := Sim.run (M := fun m m' => (Function.partialInv (fun x : Req U × Fin 3 => enc x.1 x.2) m.u).map β = m'.put ∧ (m.u.unpair.1, m.m) = (m'.u.unpair.1, m'.m))
      (μ := fun m => (Function.partialInv (fun x : Req U × Fin 3 => enc x.1 x.2) m.u).map β) (μ' := (·.put)) (C := fun m y => y = mix m.put y)
      (v := fun m => (m.u.unpair.1, m.m)) (v' := fun m => (m.u.unpair.1, m.m)) (fun _ _ => id) (Sim.tree (τ := X.tri k enc σ false) (τ' := X.tri k enc (fun q => {σ q with ans := fun i => β (q, i)}) true) (fun _ q _ _ t => by
        unfold World.tri
        exact tri_sim (fun i _ _ _ => ⟨⟨congrArg (Option.map β) (Function.partialInv_left enc_inj (q, i)), rfl⟩, fun y c => (congrArg (rdc i) c).trans (rdc_mix ..)⟩) t) _ _ _) (.ofFn ω)
      (fresh_pts enc_inj (fun _ _ _ => rfl) (fun _ q a => (inq_ok q (lnk_len _)).imp_left (·.trans (by simp [nxOf, H_len]))) (fun _ q a b => (inq_ok q (lnk_len _)).imp_left
        (·.trans (by simp [nxOf, H_len]))) rfl n.2 fun q b => by cases b; exacts [n.1.2.1 q, n.1.2.2 q])
    refine n.1.1 ((X.ev_F D r k _ true ω).2 ?_)
    exact (congr (congr (congrArg (Play.EvS D r (World.Yn 2 k)) a1.out) a2) a3).mp h
  · have sh : (Core.U _).E (fun σ => (Core.U _).P (A true σ)) ≤ _ := Law.E_mono _ fun σ => Law.P_mono (B := fun ω => (X.play 3 r k σ).Shade ((X.play 3 r k σ).eff ω)) _
      fun ω ⟨q, h⟩ => (Play.shade_iff _ ω).2 (by
        obtain ⟨-, a2, a3⟩ := X.retag r k σ true (.ofFn ω)
        obtain ⟨z, m, p, u, v⟩ := h.shade
        obtain ⟨z', m', w⟩ := List.mem_map.1 (a3.symm ▸ List.mem_map_of_mem m :)
        exact ⟨z', m', p, (congrFun a2 p).trans_ne u, v.trans (congrArg Prod.snd w).symm⟩)
    have ht : (Core.U _).E (fun σ => (Core.U _).P (A false σ)) ≤ (Core.U _).E fun σ => (Core.U _).P (A true σ) :=
      (Law.E_comm ..).trans_le ((Law.E_mono _ fun ω => X.hits r k (.ofFn ω)).trans_eq (Law.E_comm ..))
    refine (Law.E_mono _ fun σ => (Law.P_or ..).trans (add_le_add ((Law.P_or ..).trans (add_le_add le_rfl (Law.P_or ..))) (cleanLinks_le _ (P σ).eff_loc (P σ).eff_0))).trans ?_
    simp only [Law.E_add, Law.E_const]
    have : 24 * (X.T : ℝ) ^ 2 / 2 ^ 256 ≤ 40 * X.T ^ 2 / 2 ^ 256 := by gcongr; norm_num
    linarith
theorem ev45 (d : ∀ h, (W.dev h).Z h) : ∀ U (X : World W U), X.pr 4 (Play.Ev D) = X.pr 5 (Play.Ev D) := fun U X => by
  rw [X.pr_eq, X.pr_eq]
  refine congrArg _ (funext fun r => congrArg _ (funext fun k => (Law.E_comm _ _ _).trans (Eq.trans (Law.E_congr _ fun ω => ?_) (Law.E_comm _ _ _))))
  have p := fun n σ => Q.part_eq (fun z => World.rest r (World.Yn n k) z (World.dv n W k σ z.1)) X.first (fun _ => none) [] (.ofFn ω)
  simp only [Play.ev_iff, Play.fin, World.play, World.all_eq, Q.init]
  rcases e : X.first.part (fun _ => none) [] (.ofFn ω) with _ | ⟨z, g, ms, l⟩ <;> simp only [e, Option.elim] at p <;> simp only [p]
  · simp [Play.EvS]
  choose e he using d z.1
  let co := fun (L : Luck) (i : Fin 3) => (L.ans i).out [416, 816, 222][i] 1
  let φ : Req U → Luck ≃ Luck := fun q =>
    ⟨fun L => {L with sy := e (k q.u).1 q.k (co L 0) (co L 1) (co L 2) L.sy}, fun L => {L with sy := (e (k q.u).1 q.k (co L 0) (co L 1) (co L 2)).symm L.sy},
      fun L => congrArg (fun s => {L with sy := s}) (Equiv.symm_apply_apply _ _), fun L => congrArg (fun s => {L with sy := s}) (Equiv.apply_symm_apply _ _)⟩
  have t : ∀ σ, World.dv (α := Out W.1) 4 W k σ z.1 = World.dv 5 W k (Equiv.piCongrRight φ σ) z.1 := fun σ =>
    funext₂ fun q f => (press45 _ q _ (he _ _ _ _ _ _) f).symm
  simp only [t]
  exact Core.E_equiv (Equiv.piCongrRight φ) fun σ => let s := l.foldl Ms.raw ⟨World.rest r (World.Yn 5 k) z (World.dv 5 W k σ z.1), g, ms⟩
    ind (Play.EvS D r (World.Yn 5 k) s.t.out s.g (s.ms.map fun z => (z.2.u, z.2.m)))
end ByteValidator
#print axioms ByteValidator.ev01
#print axioms ByteValidator.ev23
#print axioms ByteValidator.ev45
