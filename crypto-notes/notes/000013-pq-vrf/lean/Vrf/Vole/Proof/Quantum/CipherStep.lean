import Vrf.Vole.Proof.Quantum.CipherDesk
/-! # Step 2 on the cipher -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Plant Qrom Late Nizk Fintype
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
attribute [local implicit_reducible] hashed hashedFaker
theorem mean_unif_any {α : Type} (i j : Fintype α) [Nonempty α] (φ) : mean (@unif α i _) φ = mean (@unif α j _) φ := by congr!
theorem rand_new {K α : Type} {C : K → Type} {ν : (k : K) → PMF (C k)} {T : Over C} {k} (h : T k = none) (f : C k → Prog K C α) (φ) :
    mean (lawWith (rand ν) (call k >>= f) T) φ = mean (ν k) fun w => mean (lawWith (rand ν) (f w) (update T k (some w))) φ := by
  rw [mean_lawWith_call_seq]; simp only [rand, Env.random, h, mean_map]
theorem Kit.both_congr {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {κ : Kit R X ζ} {hS wit slot σ r s g g'}
    (w : κ.Drawn × κ.T.Tops × Kit.Tapes1 S) (a) (h : ∀ a y, κ.explained hS g σ s r w.1.1 a y = κ.explained hS g' σ s r w.1.1 a y) :
    (κ.paths hS wit slot).both σ r s w g = (κ.paths hS wit slot).both σ r s (w.1, a, w.2.2) g' := by simp only [h]
theorem Kit.left_both {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {κ : Kit R X ζ} {hS wit slot} [Fintype (Pt R X)] {ε}
    (ok : κ.H.Ok ε) (hR : R.Graded (S.dm + 1)) {g g' s σ} {r : Note R X} (hx : R.Holds (s, r.2.2) r.2.1) (hw : Nonempty S.E → S.cut r.2.1 ≠ 0)
    {P i c y} (hm : (P, some (i, c, y)) ∈ κ.drawn.support) (u a t) (h : Late.fill (κ.H.hid σ c y u t) g = g)
    (h' : ∀ z, κ.explained hS g σ s r P (i, c, y) z = κ.explained hS g' σ s r P (i, c, y) z)
    (wr : ∀ m : κ.Kept, writes m r.2.1 = (planOv (κ.d m.v.h) m.plan).or (lack m r.2.1)) :
    (κ.paths hS wit slot).left σ r s (P, κ.H.base c y u) g =
      ((κ.paths hS wit slot).both σ r s ((P, some (i, c, y)), a, t) g').map fun y => (y.1, y.2.2) := by
  simp only [Option.elim_some, shifted, show κ.found P = some (i, c) from (mem_drawn hm).1, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun k => congrArg (PMF.map · _) (funext fun z => ?_))
  have := paths_agree (hS := hS) ok hR hx hw hm (g := g) (σ := σ) u t k z rfl
  rw [h, h'] at this
  exact this.trans (congrArg (_, ·) (wr _).symm)
abbrev CipherTree.Pl (F : CipherTree) {G : Type} (RG : G → Type) (P : Type) := Asker RG (Two F.Ans F.MoreAns) F.R.St Unit P
/-- The prover of Statement/Protocol.lean. -/
@[reducible] def CipherTree.kers (F : CipherTree) [F.Way] (hS : F.S.Exact) (wit : Kit.Wit0 (S := F.S) F.R) (g : F.Tb) : F.Kers (Proof F.kit.O) :=
  ⟨_, F.kit.pick wit g, fun σ r s w g => ((F.kit.paths hS wit fun _ => none).both σ r s w g).map fun y => (y.1, y.2.2),
    (F.kit.paths hS wit fun _ => none).left⟩
namespace CipherTree.Fix
variable {F : CipherTree} [F.Way] {P : Type} {x : Fix F P} [Fintype F.P] [Fintype F.Pts] {G α : Type} {RG : G → Type} (side : Table RG)
omit [Fintype F.P] in
theorem ok : F.kit.H.Ok (1 / card F.Seed) := Whole.paths_ok wholeOpens
section
variable {μ D g wit hS}
omit [Fintype F.P] [Fintype F.Pts] in
theorem pick_eq (D E g wit) : F.kit.pick wit (F.merge (F.sh D) E g) = F.kit.pick wit g :=
  Kit.pick_congr (fun z h => by cases z <;> first | rfl | exact h.elim) _
theorem both_law (E s) : sims ⟨μ, D, g, F.kers hS wit g⟩ E s = F.kit.simulated wit (F.merge (F.sh D) E g) s := by
  refine ext_mean fun ψ => ?_
  rw [← Kit.paths_right (hS := hS) (slot := fun _ => none) ok, Slots.serveR, sims, mean_bind, mean_bind]
  refine (congrArg (mean · _) (congrFun (pick_eq D E g wit) s).symm).trans (congrArg _ (funext fun y => ?_))
  rcases y with _ | ⟨σ, r⟩
  · rfl
  let φ (a : F.kit.Drawn) (t) := mean ((F.kit.paths hS wit fun _ => none).both σ r s (a, (default : F.Seed × F.Seed), t)
    (F.at' (F.sh D σ) E g)) fun y => ψ ⟨y.1, some σ, y.2.2, a.2 = none⟩
  have bm (w : F.kit.Drawn × F.kit.T.Tops × Kit.Tapes1 F.S) : (F.kit.paths hS wit fun _ => none).both σ r s w (F.merge (F.sh D) E g) =
      (F.kit.paths hS wit fun _ => none).both σ r s (w.1, (default : F.Seed × F.Seed), w.2.2) (F.at' (F.sh D σ) E g) := by
    refine Kit.both_congr w _ fun ⟨i, c, o⟩ y => ?_
    exact explained_congr hS (fun z m => merge_mine z (.inl (.inl (by
      rcases (reads_few _ σ c o).2 z m with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)))) (fun z n => merge_mine z (.inl (.inr n))) ..
  refine (((mean_bind ..).trans (congrArg _ (funext fun w => (mean_map ..).trans (mean_map ..)))).trans (conv_law φ)).trans (Eq.trans ?_ (Eq.symm ((mean_bind ..).trans
    (congrArg _ (funext fun w => (mean_map ..).trans (congrArg (mean · _) (bm w) : _ = φ w.1 w.2.2))))))
  refine Eq.symm ((mean_bind ..).trans (congrArg _ (funext fun a => (mean_map ..).trans ((mean_unif_any _ inferInstance _).trans ?_))))
  rw [mean_unif_prod]
  exact mean_const _ (mean (unif _) (φ a))
theorem mid_law (E s) : mids ⟨μ, D, g, F.kers hS wit g⟩ E s = F.kit.mid wit (F.merge (F.sh D) E g) s := by
  refine ext_mean fun ψ => ?_
  rw [← Kit.paths_left (hS := hS) (slot := fun _ => none), Slots.serveL, mids, mean_bind, mean_bind]
  simp only [pick_eq]
  refine congrArg _ (funext fun y => ?_)
  rcases y with _ | ⟨σ, r⟩
  · simp only [Option.elim_none]; rfl
  simp only [Option.elim_some, mean_bind, mid, mean_map, Kit.midAt_congr ok (σ := σ) (fun z n => merge_mine (E := E) (g := g) z (.inl n))
    fun _ _ _ => ⟨merge_mine (σ := σ) _ (.inr trivial), merge_mine (σ := σ) _ (.inr trivial)⟩]
  exact mean_unif_any ..
theorem kers_agree (hR : F.R.Graded (F.dm + 1)) (hv : Kit.Valid wit) : (F.kers hS wit g).Agree := fun s σ r hy P i c y dr u a t g g' b n e =>
  Kit.left_both (hS := hS) (wit := wit) (slot := fun _ => none) ok hR (hv s _ (Kit.picked hy).1).1 (hv s _ (Kit.picked hy).1).2
    dr (σ := σ) u a t b (fun _ => explained_congr hS n (fun z n => e z (by
      replace n := n.imp_right (F.kit.chain.sub _ _)
      rcases n with n | n <;> cases z <;> first | exact Bool.false_ne_true | exact n.elim)) ..) fun m => funext fun z => by
    refine congrArg (Option.or _) ?_
    cases z with
    | label => exact Kit.told_label ..
    | _ => rfl
end
omit [Fintype F.Pts] in
theorem mean_sims (E s ψ) : mean (x.sims E s) ψ = mean (x.k.pick s) fun y => y.elim (ψ none') fun y =>
    mean (unif F.Show) fun w => mean (x.both E s y.1 y.2 w) ψ :=
  (mean_bind ..).trans (congrArg _ (funext fun y => by cases y; exacts [mean_pure .., mean_bind ..]))
omit [Fintype F.Pts] [Fintype F.P] in
theorem mean_mids (E s ψ) : mean (x.mids E s) ψ = mean (x.k.pick s) fun y => y.elim (ψ none') fun y =>
    mean (unif _) fun a => mean (x.mid E s y.1 y.2 a) ψ :=
  (mean_bind ..).trans (congrArg _ (funext fun y => by cases y; exacts [mean_pure .., mean_bind ..]))
variable (p : F.Pl RG P α)
abbrev late (E : F.Cip) := Common.under (rand (F.cells x.μ)) (clerk side True (·.1.reply) (x.look E) (x.sv E))
omit [Fintype F.Pts] in
theorem late_fresh (E) (φ : α × Notes F.R.St x.Nt → ℝ≥0∞) : mean (lawWith (late side E) p ([], fun _ => none)) (fun r => φ (r.1, r.2.1)) =
    mean (lawWith (counter side True (·.1.reply) (x.look E) (x.fresh E)) p []) φ := by
  have := clerk_fresh (once := True) (rep' := (·.1.reply)) (side := side) (rep := (·.1.reply)) (look := x.look E) (look' := x.look E) (sv' := x.fresh E) id
    (F.cells x.μ) (fun _ => rfl) (by simp [Late.read]) inv_start (fun s l T _ => inv_keeps E s l T) (fun s l T _ i ψ => by
      rw [sv_law E s l i, fresh, mean_bind]
      refine congrArg _ (funext fun y => ?_)
      cases y <;> simp [mean_map, Late.read]) p φ
  simpa only [Late.read, Prod.map_id, List.map_id] using this
omit [Fintype F.Pts] in
theorem fresh_sim (E) (φ : α × Notes F.R.St (F.Out' P) → ℝ≥0∞) :
    mean (lawWith (counter side True (·.1.reply) (x.look E) (x.fresh E)) p []) (fun r => φ (r.1, read Prod.fst r.2)) =
      mean (lawWith (counter side True (·.reply) (fun l => F.look x.D E (view l x.g)) fun s _ =>
        x.sims E s) p []) φ := by
  refine Eq.trans (late_fresh (x := x) side p E fun r => φ (r.1, Late.read Prod.fst r.2)).symm ?_
  exact clerk_fresh (side := side) (once := True) (rep := fun y : x.Nt => y.1.reply) (look := x.look E) (rep' := (·.reply))
    (look' := fun l => F.look x.D E (view l x.g)) (sv := x.sv E) (sv' := fun s _ => x.sims E s)
    (Inv := x.Inv) Prod.fst (F.cells x.μ) (fun _ => rfl) (fun _ => rfl) inv_start (fun s l T _ => inv_keeps E s l T)
    (fun s l T _ i ψ => (sv_law E s l i fun r => ψ r.1.1).trans (mean_sims E s ψ).symm) p φ
omit [Fintype F.Pts] in
theorem code_law (E s l) (T : Over (F.Cells x.μ)) (i : ∀ k, x.cnt l k.1 ≤ k.2 → T (.inl k) = none ∧ T (.inr k) = none) (ψ : Nt' F P × Over (F.Cells x.μ) → ℝ≥0∞) :
    mean (lawWith (rand (F.cells x.μ)) (x.realCode E s l) T) ψ = mean (x.k.pick s) fun y => y.elim (ψ ((none', none), T)) fun y =>
      (x.seat l y.1).elim (mean (unif _) fun a => mean (x.mid E s y.1 y.2 a) fun o => ψ ((o, some y.1), T)) fun k =>
        mean (unif F.Show) fun w => mean (unif (F.Adr → F.Seed)) fun u => mean (x.mid E s y.1 y.2 (w.1, F.tops w.1 (Sum.elim u w.2))) fun o =>
          ψ ((o, some y.1), update (update T (.inl k) (some w)) (.inr k) (some u)) := by
  rw [realCode, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun y => ?_)
  rcases y with _ | y
  · exact mean_pure ..
  rcases e : x.seat l y.1 with _ | k <;> simp only [Option.elim_some, Option.elim_none, e]
  · simp only [mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_sample]
  · have := i k (seat_some e).2.ge
    erw [LawfulMonad.bind_assoc, rand_new this.1]
    refine congrArg _ (funext fun w => ?_)
    erw [LawfulMonad.bind_assoc, rand_new ((update_of_ne Sum.inr_ne_inl ..).trans this.2)]
    refine congrArg _ (funext fun u => ?_)
    erw [LawfulMonad.pure_bind, mean_lawWith_map, mean_lawWith_sample]
omit [Fintype F.Pts] in
theorem real_mid (E) (φ : α → ℝ≥0∞) : (mean (pi (F.cells x.μ)) fun c =>
    mean (lawWith (counter side True (·.1.reply) (x.look E) (x.real E (plans c) (seeds c))) p []) fun r => φ r.1) =
      mean (lawWith (counter side True (·.reply) (fun l => F.look x.D E (view l x.g)) fun s _ =>
        x.mids E s) p []) fun r => φ r.1 := by
  have e (c) : x.real E (plans c) (seeds c) = fun s l => fixed c (x.realCode E s l) := by
    funext s l
    rw [realCode, fixed_bind, Math.fixed_sample]
    refine congrArg _ (funext fun y => ?_)
    rcases y with _ | y
    · rfl
    simp only [Option.elim_some, fixed_bind, fixed_map, Math.fixed_sample]
    rcases x.seat l y.1 with _ | k
    · simp only [Option.elim_none, Math.fixed_sample]
    · simp only [Option.elim_some, fixed_bind, Math.fixed_call, PMF.pure_bind, Math.fixed_pure]
      rw [show (fun a => seeds c (k, a)) = Sum.elim (c (.inr k)) (c (.inl k)).2 from funext fun a => by cases a <;> rfl]; rfl
  simp only [e]
  rw [eager_clerk (F.cells x.μ) p fun r _ => φ r.1]
  simp only [mean_const]
  refine clerk_fresh (side := side) (once := True) (rep := fun y : Nt' F P => y.1.reply) (look := x.look E) (rep' := (·.reply))
    (look' := fun l => F.look x.D E (view l x.g)) (sv := x.realCode E) (sv' := fun s _ => x.mids E s)
    (Inv := fun l T => ∀ k, x.cnt l k.1 ≤ k.2 → T (.inl k) = none ∧ T (.inr k) = none) Prod.fst (F.cells x.μ)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun s l T _ i r hr => ?_) (fun s l T _ i ψ => ?_) p fun r => φ r.1
  · by_contra n
    have := code_law E s l T i fun a => ind (a = r)
    rw [mean_ind_eq, (mean_congr _ (g' := fun _ => 0) fun y _ => ?_).trans (mean_const ..)] at this
    · exact hr this
    have old (o) : ind ((o, T) = r) = 0 := ind_neg fun e => n fun k h => e ▸ i k ((cnt_le ..).trans h)
    rcases y with _ | ⟨σ, y⟩
    · exact old _
    rcases e : x.seat l σ with _ | k <;> simp only [Option.elim_some, Option.elim_none, e, old, mean_const]
    have new (o w u) : ind (((o, some σ), update (update T (.inl k) (some w)) (.inr k) (some u)) = r) = 0 := ind_neg fun c => n fun k' h => by
      subst c
      have : k' ≠ k := fun c => by
        subst c
        have := cnt_new (x := x) s o σ l
        rw [← (seat_some e).1] at this
        exact absurd (this.symm.trans_le h) (by have := (seat_some e).2; omega)
      simpa [update_of_ne, this] using i k' ((cnt_le ..).trans h)
    simp only [new, mean_const]
  · refine (code_law E s l T i fun r => ψ r.1.1).trans (Eq.trans ?_ (mean_mids E s ψ).symm)
    refine congrArg _ (funext fun y => ?_)
    rcases y with _ | y
    · rfl
    simp only [Option.elim_some]
    rcases x.seat l y.1 with _ | k
    · rfl
    simp only [Option.elim_some]
    rw [mean_unif_prod, mean_unif_prod]
    refine congrArg _ (funext fun P => ?_)
    rw [← tops_law P fun a => mean (x.mid E s y.1 y.2 (P, a)) ψ, ← mean_unif_congr (Equiv.sumArrowEquivProdArrow F.Adr F.Shown _).symm, mean_unif_prod, mean_comm]
    rfl
omit [Fintype F.Pts] in
theorem planted_law (φ : α → ℝ≥0∞) : (mean (unif F.Cip) fun E => mean (pi (F.cells x.μ)) fun c => mean (lawWith (counter side True (·.1.reply)
    (x.look (planted c E)) (x.real (planted c E) (plans c) (seeds c))) p []) fun r => φ r.1) = mean (unif F.Cip) fun E =>
      mean (pi (F.cells x.μ)) fun c => mean (lawWith (counter side True (·.1.reply) (x.look E) (x.real E (plans c) (seeds c))) p []) fun r => φ r.1 := by
  let Φ (pl) (E : F.Cip) (ω) := mean (lawWith (counter side True (·.1.reply) (x.look E) (x.real E pl ω)) p []) fun r => φ r.1
  have a := mean_cells (T := fun _ => none) (fun _ => rfl) fun pl ω => mean (unif F.Cip) fun E => Φ pl (run ω (F.tris pl) [] E) ω
  have b := mean_cells (T := fun _ => none) (fun _ => rfl) fun pl ω => mean (unif F.Cip) fun E => Φ pl E ω
  rw [mean_comm, mean_comm (unif F.Cip)]
  refine a.trans (Eq.trans (congrArg _ (funext fun pl => ?_)) b.symm)
  have e : atop' (fixedAt (F := F) (μ := x.μ) fun _ => none) = id := funext₂ fun ω ⟨_, y⟩ => by cases y <;> rfl
  rw [e]
  have := law (F.tris pl) (tris_ord pl).1 (tris_ord pl).2 (Φ pl) fun t m ω y => funext fun E => by
    obtain ⟨k, a, ha, rfl⟩ := mem_tris.1 m
    have this (k') : F.tops (pl k') (fun b => update ω (F.tri k a).oi y (k', b)) = F.tops (pl k') fun b => ω (k', b) := by
      have n := ((arcs_pair _).2 a ha).2
      simp only [tops]
      refine congrArg₂ Prod.mk (update_of_ne (fun e => ?_) ..) (update_of_ne (fun e => ?_) ..) <;> obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      exacts [n.1 (e' ▸ Tr.spot_place ..), n.2 (e' ▸ Tr.spot_place ..)]
    simp only [Φ]; unfold real; simp only [this]
  show (mean _ fun ω => mean _ fun E => Φ pl (run ω (F.tris pl) [] E) ω) = mean _ fun ω => mean _ fun E => Φ pl E ω
  convert this
omit [Fintype F.Pts] in
theorem agree_le (ag : x.k.Agree) (E c s l) (ψ : Nt' F P → ℝ≥0∞) : mean (fixed c (x.sv E s l)) (fun y => ψ (x.drop y) *
    ind (¬ (x.Bad ((s, y) :: l) ∨ x.Off E c ((s, y) :: l)))) ≤ mean (x.real (planted c E) (plans c) (seeds c) s (read x.drop l)) ψ := by
  rw [sv, real, fixed_bind, Math.fixed_sample, mean_bind, mean_bind]
  refine mean_mono _ fun y hy => ?_
  rcases y with _ | ⟨σ, r⟩
  · exact ((mean_pure (none', none) _).trans_le (mul_le_of_le_one_right' (ind_le_one _))).trans_eq (mean_pure _ ψ).symm
  simp only [Option.elim_some, fixed_bind, fixed_map, Math.fixed_sample, mean_bind, mean_map]
  rcases e : x.seat (read x.drop l) σ with _ | k
  · refine le_of_eq_of_le ((mean_congr _ fun w _ => (mean_congr _ fun o _ => ?_).trans (mean_const _ 0)).trans (mean_const ..)) zero_le
    have n : ¬ _ := fun h => by rw [seat, dif_pos h] at e; cases e
    rw [ind_neg (not_not.2 (.inl (.inr (.inl ⟨F.sh x.D σ, (Nat.lt_succ_of_le (not_lt.1 n)).trans_eq
      (cnt_new (x := x) s o σ (read x.drop l)).symm⟩)))), mul_zero]
  simp only [Option.elim_some, Math.fixed_call, mean_pure]
  by_cases off : x.OffAt E c σ k (c (.inl k))
  · refine le_of_eq_of_le ((mean_congr _ fun o _ => ?_).trans (mean_const _ 0)) zero_le
    rw [ind_neg (not_not.2 ((Classical.em _).imp (fun m => .inr (.inr m)) fun m => .inr ⟨m, _, _, _, rfl, off⟩)), mul_zero]
  rcases f : F.kit.found (plans c k) with _ | ⟨i, ch⟩
  · refine le_of_eq_of_le ((mean_congr _ fun o ho => ?_).trans (mean_const _ 0)) zero_le
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rw [ind_neg (not_not.2 (.inl (.inl ⟨_, List.mem_cons_self, congrArg (Option.map _) f⟩))), mul_zero]
  refine (mean_mono _ fun o _ => mul_le_of_le_one_right' (ind_le_one _)).trans_eq ?_
  obtain ⟨n1, n2⟩ := not_or.1 off
  obtain ⟨a, b⟩ := fill_hid f (d := k.1) (E := planted c E) (g := x.g) (σ := σ) (ω := fun a => seeds c (k, a)) fun a ha => holds n1 E ha
  have cv : (F.conv (c (.inl k))).1 = (plans c k, some (i, ch, (F.opened ch).map fun a => (c (.inl k)).2 (.inl a))) :=
    Prod.ext rfl (congrArg (Option.map _) f)
  have dr : (F.conv (c (.inl k))).1 ∈ F.kit.drawn.support := by
    by_contra n
    have := conv_law (F := F) fun a _ => ind (a = (F.conv (c (.inl k))).1)
    simp only [mean_const] at this
    rw [mean_ind_eq, not_not.1 n, mean_ind_eq_zero] at this
    exact this _ (by simp) rfl
  rw [(seat_some e).1] at b
  have := ag s σ r hy _ _ _ _ (cv ▸ dr) _ (default : F.Seed × F.Seed) (F.conv (c (.inl k))).2.2 _ _ b
    (fun z m => not_not.1 fun n => n2 ⟨_, congrArg Prod.snd cv, z, m, n⟩) fun z n => by cases z <;> first | rfl | exact (n rfl).elim
  erw [← cv, a] at this
  rw [mid, both, mean_map, mean_map]
  erw [this]
  exact congrArg (mean _) (funext fun a => by simp only [drop, cv, reduceCtorEq, Option.map_some])
end CipherTree.Fix
end Vrf.Vole
