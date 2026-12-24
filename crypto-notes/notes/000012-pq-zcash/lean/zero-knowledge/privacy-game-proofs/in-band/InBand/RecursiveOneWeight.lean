import InBand.RecursiveStepGiveBlock
/-! One weight bounds the plays of both sides -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {rs : List Nat} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
variable {t : Bool → Bool}
theorem steps (hP : P.Ok) (k : PubOk P C A W) {κ rq} : ∀ q, C.allows P.E P.M (X P R) q → StepOk N P S R rs ω C A W t κ rq q
  | .seen i β, a => step_seen k i β a | .unseen d i, a => step_unseen k d i a | .build c x β, a => step_build hP k c x β a
  | .hear _ y, _ => fun ih => (asks k y.1 [] fun _ => (step_same k rfl (ih _)).weak fun _ _ i _ => i.1).weak
      fun _ _ i _ => ⟨i, List.nil_subset _⟩
  | .give a x, l => step_give k a x l | .block b, _ => step_block hP k b
theorem sim_call (k : PubOk P C A W) {K : Bool → Hon U → Nat × Box → Play Tag} (c)
    (ih : ∀ r, SimAt N ω P S rs C (fun s h => K s h r) (Inv P R ET C { A with B := r.2 } W)) :
    SimAt N ω P S rs C (fun s h => callT P S C.L A.B c (K s h)) (Inv P R ET C A W) := by
  cases c with
  | ask c => obtain ⟨v, g⟩ := ask_det k c.1 c.2; exact .ask (fun σ n i F => ⟨g σ n i F, i.hear v⟩) (ih (v, A.B))
  | enc => exact ih (0, A.B)
  | dec => exact ih (0, A.B)
  | boxS x w D =>
    refine (asks k D [] fun vs => (ih _).weak fun σ n i _ => i.1.setBox (fun y m => .inl ?_) ?_).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    · unfold Box.addS at m; split at m <;> exact m
    unfold Box.addS; split
    swap; exact fun _ => .inl
    rename_i c
    exact List.forall_mem_cons.2 ⟨.inr (c.2.1.2 ▸ List.cons_subset_cons 0 (by simpa using i.2) (PrunedLedger.look_mem D vs _)), fun _ => .inl⟩
  | boxV x w D =>
    refine (asks k D [] fun vs => (ih _).weak fun σ n i _ => i.1.setBox ?_ (by unfold Box.addV; split <;> exact fun _ => .inl)).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    unfold Box.addV; split
    swap; exact fun _ => .inl
    refine List.forall_mem_cons.2 ⟨.inr (.inr fun y m => ?_), fun _ => .inl⟩
    obtain ⟨t, a, rfl⟩ := outs_val (And.right ‹_›) y m
    exact List.cons_subset_cons 0 (by simpa using i.2) (PrunedLedger.look_mem D vs _)
  | lift x ℓ ℓ' =>
    refine Sim.detB (fun σ n i F => DetOf.shw ((i.ctx F).anchor _)) (Sim.detB (fun σ n i F => DetOf.shw ((i.ctx F).anchor _))
      ((ih _).weak fun σ n i _ => i.setBox ?_ (by dsimp only; split <;> exact fun _ => .inl)))
    dsimp only; split
    exacts [List.forall_mem_cons.2 ⟨.inr (.inl ⟨x, And.left ‹_›, rfl⟩), fun _ => .inl⟩, fun _ => .inl]
  | free x tx D =>
    refine (asks k D [] fun vs => (ih _).weak fun σ n i _ => i.1.setBox ?_ ?_).weak fun σ n i _ => ⟨i, List.nil_subset _⟩ <;>
      dsimp only <;> split
    exacts [List.forall_mem_cons.2 ⟨.inr (.inr fun y m => .tail _ (i.2 (List.mem_append_left _ (‹_ ⊆ vs› m)))),
      fun _ => .inl⟩, fun _ => .inl, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ =>
        .inr (.tail _ (i.2 (List.mem_append_left _ (‹_ ⊆ vs› (.tail _ (.head _)))))), fun _ => .inl⟩, fun _ => .inl]
theorem sim_game (hP : P.Ok) : ∀ (a : Adv G) {rq ps C A W}, PubOk P C A W → Ghost ps C →
    SimAt N ω P S rs C (fun s h => gameT P S R s (t s) ET a rq ps C h A) (Inv P R ET C A W)
  | .out b, _, _, _, _, _, k, _ => .ret b (k.adm.imp fun _ a => ⟨a, a.keeps⟩)
  | .call c a, rq, ps, C, A, W, k, g => by
    have k' : ∀ B en, PubOk P C ⟨A.gv, A.ups, B, en⟩ W := fun _ _ => ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8, k.9, k.10, k.11⟩
    have := sim_call (S := S) (rs := rs) (ω := ω) (R := R) (N := N) k c fun r => sim_game hP (a (r.1, mb r.2)) (rq := rq) (k' r.2 _) g
    cases c <;> try exact this
    swap; exact sim_dec k _ _ fun _ _ k' => sim_game hP (a _) k' g
    rename_i e r M x
    obtain ⟨v, f⟩ := ask_det (S := S) (rs := rs) (ω := ω) (R := R) k .pub [e, r, M.pk, M.v, M.ψ, M.rcm, x]
    exact .ask (I' := Inv P R ET C { A with enc := A.enc ++ [⟨v, e, M, x⟩] } W) (fun σ n i F => let j := i.hear v
      ⟨f σ n i F, j.1, j.2, j.3, j.4, j.5, j.6, j.7, j.8, j.9, j.x.sb,
        List.forall_mem_append.2 ⟨j.x.en, List.forall_mem_singleton.2 (.head _)⟩, j.x.pk, j.x.lnd⟩)
      (.det (fun σ n i F => i.apartT F i.x.en) (sim_game hP (a _) (k' _ _) g))
  | .query q a, rq, ps, C, A, W, k, g => by
    simp only [gameT]
    split
    swap
    · exact step_same (κ := fun s r => gameT P S R s (t s) ET (a r.1) rq ps (C.after P.E q r.1) r.2.1 r.2.2) k
        (by cases q <;> rfl) fun A' W' k' => sim_game hP (a .refused) k' (by cases q <;> exact ⟨g.1, g.2, g.3, g.4, g.5, g.6⟩)
    rename_i al
    obtain ⟨g', nd, w, j, γ, al', -⟩ := early_spec g al
    generalize early P R C q = l at *
    have le : C.toHist.Le (C.real (C.pays ++ l)).toHist := ⟨List.prefix_append .., fun _ => id, fun _ => id⟩
    have len := fun x m d => (Prod.mk.inj ((w x m).2 d).2.2).1.symm
    refine Sim.shrink (sim_names l k.ok nd (fun x m => ⟨(w x m).1, fun d => ⟨((w x m).2 d).1, ((w x m).2 d).2.1, len x m d⟩⟩) ?_)
      fun τ (b : Adm (C.real (C.pays ++ l)).toHist τ) => b.mono le
    simp only [← step_set (q := q) (γ := γ)]
    refine steps hP ⟨j.elim (fun e => by simpa [e] using k.adm) fun ⟨_, j⟩ => adm_ex j, fun u p b => (look_cases b).elim
      (k.pays u p) fun b => ⟨((w _ (look_mem b.2)).2 false).2.1.1, fun d => ⟨len _ (look_mem b.2) d, ((w _ (look_mem b.2)).2 d).1⟩⟩,
      k.bk, k.vr, k.dom, fun u m => (k.spent u m).imp fun _ g => ⟨look_app g.1, g.2⟩, k.gn,
      fun r m => (k.ups r m).mono le fun _ => id, fun l m => (k.ok l m).mono le, k.rc, k.ek⟩ _ al' fun x A' W' k' => ?_
    rw [after_set] at k' ⊢
    exact sim_game hP (a x) (rq := Function.update rq C.t (req x)) k' (g'.after al x)
theorem start {𝓑} : ∀ (l : List Nat) {K : Bool → List Nat → Play Tag}, l.Nodup → (∀ a ∈ l, a < U) →
    let I := fun (l : List Nat) (σ : Hid (Hon U) (Id U)) =>
      σ.π = [] ∧ σ.h = ⟨[], [], []⟩ ∧ ∀ y ∈ σ.D, ∃ a ∉ l, y.1 = .r a ∧ a < U
    (∀ vs, Sim N ω tt [] 𝓑 (fun s _ => K s vs) (I [])) →
    Sim N ω tt [] 𝓑 (fun s _ => each (fun a => dec (sigKey .h (.atom (2 * a)))) l (K s)) (I l)
  | [], _, _, _ => fun h => h _
  | a :: l, K, nd, lt => by
    intro I h
    refine Sim.dec (Sim.new (x := fun _ _ => Id.r a) (I := I (a :: l)) (J := fun _ => I l) (fun σ n i F => ⟨?_, fun v => ⟨i.1, i.2.1,
      List.forall_mem_cons.2 ⟨⟨a, (List.nodup_cons.1 nd).1, rfl, lt _ (.head _)⟩, fun y m => ?_⟩⟩⟩)
      fun v => start l (K := fun s vs => K s (v :: vs)) (List.nodup_cons.1 nd).2 (fun _ m => lt _ (.tail _ m)) fun vs => h _)
    · have C : Ctx P S rs ω (fun _ => False) σ.D σ.ans n :=
        ⟨F, fun y m => by obtain ⟨b, -, e, -⟩ := i.2.2 y m; rw [e]; trivial, nofun⟩
      refine C.fresh trivial (C.closed Tag.noConfusion) fun y m q => ?_
      obtain ⟨b, nb, e, -⟩ := i.2.2 y m
      cases (q.eq (.inl Tag.noConfusion)).trans e; exact nb (.head _)
    · obtain ⟨b, nb, e⟩ := i.2.2 y m; exact ⟨b, fun c => nb (.tail _ c), e⟩
theorem one_weight (hP : P.Ok) (a : Adv G) : ∃ 𝓑 u, Bal N [] 𝓑 u ∧
    ∀ s b n, Fix ω [] [] n → UB N ω b (playT P S R s (t s) a) [] [] n (u s b []) := by
  obtain ⟨u, w, h⟩ := start (U := U) (P := P) (S := S) (rs := []) (ω := ω) (N := N) (List.range U)
    (K := fun s rs => gameT P S R s (t s) (envT S rs) a (fun _ => none) [] .init ⟨[], [], []⟩ ⟨[], [], ⟨[], []⟩, []⟩) List.nodup_range
      (fun _ => List.mem_range.1) fun rs => by
      obtain ⟨u, w, h⟩ := sim_game (N := N) (S := S) (rs := rs) (ω := ω) (t := t) (R := R) hP a (rq := fun _ => none) (ps := []) (C := .init) (W := [])
        (A := ⟨[], [], ⟨[], []⟩, []⟩)
        ⟨adm_ex (β := fun _ => id) ⟨nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun, nofun, .nil, nofun, nofun, nofun, nofun⟩
        ⟨nofun, nofun, nofun, ⟨fun _ => id, nofun, nofun⟩, .nil, .nil⟩
      refine ⟨u, w, fun b σ n i F => ?_⟩
      have e : σ.L (tm P (envT S [])) = σ.L (tm P (envT S rs)) := List.map_congr_left fun y m => by
        obtain ⟨a, -, e, -⟩ := i.2.2 y m; rw [e]; rfl
      rw [Hid.Fix, e] at F; rw [e, ← i.2.1]
      refine h b σ n ⟨⟨by rw [i.2.1]; rfl, by rw [i.1]; rfl, nofun, by rw [i.2.1]; nofun, nofun, nofun,
        by rw [i.2.1]; nofun, by rw [i.2.1]; nofun, nofun⟩,
        by rw [i.2.1]; nofun, by rw [i.2.1]; rfl, nofun, fun y m => .inl (.inl (let ⟨a, _, e, l⟩ := i.2.2 y m; ⟨⟨a, l⟩, e⟩)),
        nofun, by rw [i.2.1]; exact fun _ ⟨_, m⟩ => (nomatch m), nofun, nofun, nofun, nofun, by rw [i.2.1]; nofun, nofun⟩ F
  exact ⟨_, u, w, fun s b n F => h b ⟨s, [], ⟨[], [], []⟩, [], []⟩ n ⟨rfl, rfl, nofun⟩ F⟩
end PrivacyGame.Recursive
