import Vrf.Vole.Proof.Quantum.CipherGap
/-! # More than μ statements with one hashed salt -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Plant Qrom Late Nizk Fintype
open scoped ENNReal
attribute [local implicit_reducible] hashed hashedFaker
theorem counter_map {G Z St P A A' α : Type} {RG : G → Type} {V : Z → Type} {side : Table RG} {once rep rep'} {look : Notes St A → Table V}
    {look' : Notes St A' → Table V} {sv sv'} (π : A → A') (hr : ∀ y, rep' (π y) = rep y) (hl : ∀ l, look' (read π l) = look l)
    (law : ∀ s l ψ, mean (sv s l) (fun y => ψ (π y)) = mean (sv' s (read π l)) ψ) (p : Asker RG V St Unit P α) (φ) :
    mean (lawWith (counter side once rep look sv) p []) (fun r => φ (r.1, read π r.2)) =
      mean (lawWith (counter side once rep' look' sv') p []) φ := by
  refine through (read π) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x l _ ψ => ?_) p φ [] trivial
  cases x with
  | prove s _ =>
    simp only [counter, find_read]
    cases List.find? (fun y => decide (once ∧ y.1 = s)) l
    · simp only [Option.map_none, Option.elim_none, mean_map, ← hr]
      exact law s l fun y => ψ (rep' y, (s, y) :: read π l)
    · simp [hr]
  | _ => simp [counter, hl]
namespace Meet.Desk
variable {G Z St P K N α : Type} {RG : G → Type} {V : Z → Type} (D : Desk V St P K N) [Fintype Z] [∀ z, Nonempty (V z)]
  [Fintype K] [Nonempty K] [Nonempty Z] [∀ z, Fintype (V z)] {ν : (z : Z) → PMF (V z)}
def Pile (t : ℕ) (l : Book V St P (K × Z)) (z : Fin (t + 1) → Z) : Prop := Injective z ∧ ∃ k, ∀ i, ∃ y ∈ l, y.2.key = some (k, z i)
/-- One value at t + 1 points (Vrf.Select.selection). -/
theorem pile_le (ok : D.Ok ν) (side : Table RG) (once : Prop) {p : Asker RG V St Unit P α} {q d h n} (hp : Late.Plays 1 q d h p)
    (hn : Law.Calls proves p n) (t : ℕ) : mean (play side once (pi ν) D.named p) (fun r => ind (∃ z, Pile t r.2 z)) ≤
      .ofReal (Core.work q d (h + n + 1) ^ (t + 1) * (1 / card K ^ t)) := by
  have run (g) : fixed g (p.serve (D.host side once) []) = lawWith (desk side once g (D.named g)) p [] := by
    rw [Late.fixed_serve]; congr 1; funext c l; exact D.fixed_host ok.far ..
  have := Select.tuples Unit Z Empty K (α × Book V St P (K × Z)) V (fun _ => Unit) ν (.pure ()) (fun _ => .closed) Qrom.all
    (fun z => decide (D.I z)) (t + 1) ⟨fun _ => D.I, fun _ => D.read, fun _ => unif K⟩ (fun _ => {y | ∀ i, y i = y 0})
    (fun _ => Core.left (p.serve (D.host side once) [])) (fun _ r => ∃ z, Pile t r.2 z) (fun r => epsilon (Pile t r.2)) q d (h + n)
    (1 / card K ^ t) (fun _ z i => ⟨decide_eq_true i, fun y => by rw [ok.law z i]⟩)
    (fun _ => ⟨Quantum.Lifting.tabled_fixed .., ?_, fun g _ y hy t => ?_⟩) ?_
  · rw [mean_pure, Select.passes, ← mean_ind_true, law_map, mean_map, Core.Proof.law_left, Env.law_random, Tape.lazy_eq_pi] at this
    simpa only [run, play, Nat.cast_add] using this
  · have := ((closed _ _ _ _ _ _).2 _ _ _ _ (D.counted side once hp hn)).2.2.2 (Z ⊕ Empty) (Two V fun _ => Unit)
      (fun x => call (R := Two V fun _ => Unit) (.inl x)) (Sum.elim Qrom.all Qrom.all) (Sum.elim (fun z => decide (D.I z)) fun _ => false) 1
      fun z => ⟨rfl, by cases e : decide (D.I z) <;> simp [e], fun _ => trivial⟩
    rwa [one_mul, one_mul] at this
  · rw [Env.closed, Env.law_fixed, Select.given, Math.fixed_via _ _ (Math.join g fun _ => ()) (fun c => by cases c <;> rfl),
      Math.fixed_left] at hy
    obtain ⟨a, k, b⟩ := epsilon_spec t
    choose x hx e using b
    have c (i) := D.named_key ok.picks ok.key (desk_inv _ _ _ _ _ _ (run g ▸ hy) _ (hx i)) (e i)
    exact ⟨a, fun i => (c i).1, fun i => (c i).2.1.trans (c 0).2.1.symm⟩
  · rw [mean_pure]
    refine le_of_eq_of_le (show _ = mean (pi fun _ : Fin (t + 1) => unif K) fun y => ind (∀ i, y i = y 0) from rfl) ?_
    rw [pi_unifs]
    refine (mean_unif_card (k := card K) (s := Finset.univ.image fun k _ => k) (fun y e => Finset.mem_image.2
      ⟨y 0, Finset.mem_univ _, funext fun i => (e i).symm⟩) Finset.card_image_le).trans_eq ?_
    have : (card K : ℝ) ≠ 0 := by simp
    congr 1; simp [pow_succ]; field_simp
end Meet.Desk
namespace CipherTree
variable {F : CipherTree} [F.Way] [Fintype F.P] [Fintype F.Pts] {G : Type} {RG : G → Type} (side : Table RG) (E : F.Cip) (g : F.Tb)
  {P : Type} (k : F.Kers P)
abbrev Wide (F : CipherTree) (P : Type) := Out (Two F.Ans F.MoreAns) P ((F.A × F.B) × (F.Pts ⊕ F.More))
def widen {K : Type} (k : Option K) (o : F.Out' P) : Out (Two F.Ans F.MoreAns) P K :=
  ⟨o.reply, k, fun | .inl z => if F.isTree z then none else o.writes z | .inr _ => none, False⟩
/-- The simulator's desk, where a request reads the hash for short salts. -/
def saltDesk : Meet.Desk (Two F.Ans F.MoreAns) F.R.St P (F.A × F.B) (F.z.Salt × k.N) where
  I z := z matches .inr (.inl _)
  read | .inr (.inl _), v => v | _, _ => Classical.arbitrary _
  pick s := (k.pick s).map (.map fun y => (.inr (.inl y.1), y))
  f _ s d y := (Fix.shows F).bind fun w => (k.both y.1 y.2 s (F.conv w) (F.at' d E g)).map fun m => widen (some d) ⟨m.1, none, m.2, False⟩
instance (z) : Fintype (Two F.Ans F.MoreAns z) := by rcases z with z | z | z <;> infer_instance
instance (z) : Nonempty (Two F.Ans F.MoreAns z) := by rcases z with z | z | z <;> infer_instance
theorem crowd_hashed (hs : F.sent = none) (named : ∀ s σ r, some (σ, r) ∈ (k.pick s).support → ∃ a, σ = F.name (s, a)) (μ) {p : F.Pl RG P Prop}
    {q d h n} (hp : Vole.Plays 1 q d h n p) :
    (mean (unif F.Salts) fun D => mean (lawWith (counter side True (·.1.reply) (Fix.look ⟨μ, D, g, k⟩ E)
      (Fix.fresh ⟨μ, D, g, k⟩ E)) p []) fun r => ind (Fix.Crowd _ r.2)) ≤
      .ofReal (Core.work q d (h + n + 1) ^ (μ + 1) * (1 / card (F.A × F.B) ^ μ)) := by
  have sh (D) : F.sh D = D := funext fun σ => by rw [CipherTree.sh, hs]; rfl
  have : Nonempty (F.Pts ⊕ F.More) := ⟨.inr (.inr (Classical.arbitrary _))⟩
  let ν : (z : F.Pts ⊕ F.More) → PMF (Two F.Ans F.MoreAns z)
    | .inr (.inl _) => unif _ | z => .pure (F.look (Classical.arbitrary _) E g z)
  have law (φ) : mean (pi ν) φ = mean (unif F.Salts) fun D => φ (F.look D E g) := by
    let f : (z : F.Pts ⊕ F.More) → F.A × F.B → Two F.Ans F.MoreAns z
      | .inr (.inl _), v => v | z, _ => F.look (Classical.arbitrary _) E g z
    have e : ν = fun z => (unif _).map (f z) := funext fun z => by
      rcases z with z | z | z <;> first | exact (PMF.map_id _).symm | exact (PMF.map_const ..).symm
    rw [e, pi_map, mean_map, pi_unifs, ← mean_unif_congr (Equiv.sumArrowEquivProdArrow _ _ _).symm, mean_unif_prod, mean_comm,
      ← mean_unif_congr (Equiv.sumArrowEquivProdArrow _ _ _).symm, mean_unif_prod]
    refine congrArg _ (funext fun D => ?_)
    refine (congrArg _ (funext fun _ => (congrArg _ (funext fun _ => congrArg φ (funext fun z => ?_))).trans (mean_const ..))).trans (mean_const ..)
    rcases z with z | z | z <;> rfl
  refine le_trans ?_ ((saltDesk E g k).pile_le (ν := ν) ⟨fun _ _ _ => rfl, fun s y hy a ha => ?_, fun _ s _ r y hy => ?_, fun z hz => ?_⟩
    side True (plays hp).1 (plays hp).2 μ)
  · rw [play, mean_bind, law]
    refine mean_mono _ fun D _ => ?_
    let x : Fix F P := ⟨μ, D, g, k⟩
    let π (o : F.Out' P) : F.Wide P := widen (o.key.map fun σ => (D σ, .inr (.inl σ))) o
    rw [desk_eq, ← counter_map (side := side) (once := True) (rep := (·.reply)) (look := fun l => F.look D E (view l g))
      (sv := fun s _ => x.sims E s) π (fun _ => rfl) (fun l => funext fun z => ?_) (fun s l ψ => ?_),
      ← Fix.fresh_sim (x := x) side p E fun r => ind (∃ z, Meet.Desk.Pile μ (read π r.2) z)]
    · refine mean_ind_mono _ fun r hr ⟨d, c⟩ => ?_
      have := lawWith_inv (Inv := fun l : Notes F.R.St x.Nt => (l.filterMap fun y => y.2.2.map (·.1)).Nodup ∧
        ∀ y ∈ l, ∀ a ∈ y.2.2, y.2.1.key = some a.1 ∧ ∃ r, a.1 = F.name (y.1, r)) (fun c l i r hr => by
          rcases mem_counter hr with e | ⟨s, y, new, hy, e⟩ <;> rw [e]
          · exact i
          obtain ⟨_ | ⟨σ, a⟩, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          · rw [(PMF.mem_support_pure_iff ..).1 hy]; exact ⟨i.1, List.forall_mem_cons.2 ⟨nofun, i.2⟩⟩
          obtain ⟨w, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
          obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
          obtain ⟨_, e⟩ := named _ _ _ ha
          refine ⟨List.nodup_cons.2 ⟨fun m => ?_, i.1⟩, List.forall_mem_cons.2 ⟨by rintro _ ⟨⟩; exact ⟨rfl, _, e⟩, i.2⟩⟩
          obtain ⟨y, my, f⟩ := List.mem_filterMap.1 m
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 f
          obtain ⟨r, f⟩ := (i.2 y my b hb).2
          exact new trivial y my (Prod.mk.inj (F.name.injective (f.symm.trans e))).1) p (s := []) ⟨List.nodup_nil, nofun⟩ r hr
      set L := ((r.2.filterMap fun y => y.2.2.map (·.1)).filter fun σ => D σ = d)
      have len : μ + 1 ≤ L.length := by
        refine c.trans_eq ?_
        simp only [L, ← List.countP_eq_length_filter, List.countP_filterMap, Fix.cnt, Late.read, List.countP_map, sh, x]
        exact List.countP_congr fun ⟨_, _, a⟩ _ => by cases a <;> simp [Fix.drop]
      refine ⟨fun i => .inr (.inl (L.get (i.castLE len))), fun i j e => Fin.castLE_injective len
        (List.nodup_iff_injective_get.1 (this.1.filter _) (by simpa using e)), d, fun i => ?_⟩
      obtain ⟨m, e⟩ := List.mem_filter.1 (L.get_mem (i.castLE len))
      obtain ⟨y, my, f⟩ := List.mem_filterMap.1 m
      obtain ⟨b, hb, f⟩ := Option.map_eq_some_iff.1 f
      refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem my), ?_⟩
      simp only [π, widen, Prod.map_snd, (this.2 y my b hb).1, Option.map_some, f, of_decide_eq_true e]
    · rcases z with z | z
      · by_cases t : F.isTree z <;> simp [view, look, List.findSome?_map, comp_def, π, widen, t]
        rw [List.findSome?_eq_none_iff.2 fun _ _ => rfl]; rfl
      · exact congrArg (Option.getD · _) (List.findSome?_eq_none_iff.2 fun y m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl)
    · simp only [Meet.Desk.named, saltDesk, Fix.sims, Fix.shows, mean_bind, mean_map]
      refine congrArg _ (funext fun y => ?_)
      rcases y with _ | ⟨σ, r⟩
      · simp only [Option.elim_none, Option.map_none, mean_pure]
        refine congrArg ψ ?_
        simp only [π, widen, Fix.none', ite_self, Option.map_none, Out.mk.injEq, true_and, and_true]
        funext z; cases z <;> rfl
      · simp only [Option.elim_some, Option.map_some, mean_map, mean_bind, Fix.both, x]
        simp only [sh, look, extra, Math.join]
        rfl
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ha; rfl
  · obtain ⟨_, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
  · rcases z with z | z | z <;> first | exact PMF.map_id _ | cases hz
end CipherTree
end Vrf.Vole
