import Vrf.Hash.Audit.Proof.Play
/-! Theorem 5: a fork gives a collision or a second preimage of a target. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core
open Quantum hiding mean mean_add mean_bind mean_map mean_mul mean_mono
variable {X Salt Msg α F : Type} {n : ℕ} {k : Kind} [Fintype Salt] [Nonempty Salt] (e : Pt k Salt Msg ↪ X) (g : X → Node)

theorem fixed_serve {Q G σ : Type} {R : Q → Type} {RG : G → Type} (g : (z : G) → RG z) (h : (x : Q) → σ → Prog G RG (R x × σ))
    (p : Prog Q R α) (s : σ) : fixed g (p.serve h s) = lawWith (fun x t => fixed g (h x t)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => exact (fixed_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem lookup_of_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} (h : (l.map Prod.fst).Nodup) {a b} (m : (a, b) ∈ l) :
    l.lookup a = some b := by
  induction l with
  | nil => cases m
  | cons u l ih =>
    obtain ⟨c, d⟩ := u
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 m with t | t
    · cases t; simp
    · rw [List.lookup_cons, show (a == c) = false from beq_false_of_ne fun q => h.1 (List.mem_map.2 ⟨_, t, q⟩)]
      exact ih h.2 t
theorem fixed_last {Q Par T In N : Type} {R : Q → Type} [Fintype Par] [Nonempty Par] {Th : Par → T → In → Prog Q R N}
    {g : (x : Q) → R x} {f : Par → T → In → N} (h : ∀ P t x, fixed g (Th P t x) = .pure (f P t x)) (a : T × In) (P l b) :
    fixed g ((challenge Th).last a (P, l, b)) =
      .pure (∃ x, (a.1, x) ∈ l ∧ (l.map Prod.fst).Nodup ∧ a.2 ≠ x ∧ f P a.1 a.2 = f P a.1 x) := by
  simp only [challenge]
  cases e : l.lookup a.1 with
  | none =>
    refine congrArg PMF.pure (propext ⟨False.elim, fun ⟨x, m, n, _⟩ => ?_⟩)
    rw [lookup_of_mem n m] at e; cases e
  | some x =>
    simp only [Option.elim, fixed_bind, h, PMF.pure_bind, fixed_pure]
    refine congrArg PMF.pure (propext ⟨fun t => ⟨x, ?_, t⟩, fun ⟨y, m, n, t⟩ => ?_⟩)
    · obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp
    · rw [lookup_of_mem n m] at e; cases e; exact ⟨n, t⟩
/-- The challenger of SM-TCR at a fixed hash. -/
def chal : (c : X ⊕ Move Addr Node) → Salt × List (Addr × Node) × Bool →
    PMF (Two (Nodes X) (Move.Reply Salt Half) c × Salt × List (Addr × Node) × Bool) :=
  fun c s => fixed g ((challenge (th (oracle e))).host c s)
theorem law_left (p : Prog X (Nodes X) α) (u) : lawWith (chal e g) (left p) u = (fixed g p).map (·, u) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, u) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _)
def simDesk (s : Salt) : Sim (StateT (List (Addr × Node)) (Prog (X ⊕ Move Addr Node) (Two (Nodes X) (Move.Reply Salt Half))))
    (Log (Addr × Node)) where
  rel p w := ∀ l l₀, lawWith (chal e g) (p l) (s, l₀, false) = .pure ((w.1, w.2.reverse ++ l), s, w.2.reverse ++ l₀, false)
  pure _ _ _ := rfl
  bind := fun {_ _ p w f _} h k l l₀ => by
    show lawWith _ (p l >>= fun r => f r.1 r.2) _ = _
    rw [lawWith_seq, h, PMF.pure_bind, k]; simp
abbrev targets (s : Salt) (v : k.Heads) := (points (nar (fun p => g (e p)) s) join k.h v).reverse
/-- The output of the reduction. -/
def named (ρ : Str k.own) (s : Salt) (v : k.Heads) (l : Fin n → k.Pos × k.Proof) : Addr × Node :=
  ((List.ofFn fun j => let t := top (noted fun p => g (e p)) ρ s (l j).1 ((l j).2.1, (l j).2.2.take k.h)
    if t.1 = root (M := Id) (nar (fun p => g (e p)) s) join k.h v ∧ (l j).2.2.length = k.h then stray (targets e g s v) t.2
    else none).findSome? id).getD (0, 0)
omit [Fintype Salt] [Nonempty Salt] in
/-- The reduction names a second input, or each accepted proof is the registrar's own from the head on. -/
theorem named_spec (ρ : Str k.own) (s : Salt) (v : k.Heads) (l : Fin n → k.Pos × k.Proof) : let G p := g (e p); let u := named e g ρ s v l
    (∃ x, (u.1, x) ∈ targets e g s v ∧ u.2 ≠ x ∧ nar G s u.1 u.2 = nar G s u.1 x) ∨
    ∀ j, opens (M := Id) G (audit (M := Id) G ρ v s) (l j).1 (l j).2 = true →
      head (M := Id) G ρ (l j).1 (l j).2.1 = v (l j).1.1 ∧ (l j).2.2 = path (M := Id) (nar G s) join k.h v (l j).1.1 := by
  intro G u
  have fst (p π) : (top (noted G) ρ s p π).1 = top (M := Id) G ρ s p π := sim_top (Sim.value _) (fun _ => rfl) ..
  have spec (j) (a : (l j).2.2.length = k.h) (b : top (M := Id) G ρ s (l j).1 (l j).2 = root (M := Id) (nar G s) join k.h v) :=
    stray_spec (nar G s) join k.h v (h_le k) (l j).1.1 (x := head (M := Id) G ρ (l j).1 (l j).2.1) a b
  simp only [← lastOut_congr (T := targets e g s v) (T' := points (nar G s) join k.h v) fun _ => List.mem_reverse, ← stray_top] at spec
  cases c : (List.ofFn fun j => let t := top (noted G) ρ s (l j).1 ((l j).2.1, (l j).2.2.take k.h)
    if t.1 = root (M := Id) (nar G s) join k.h v ∧ (l j).2.2.length = k.h then stray (targets e g s v) t.2 else none).findSome? id with
  | none =>
    refine .inr fun j o => ?_
    obtain ⟨a, b⟩ := (opens_iff ..).1 o
    have := List.findSome?_eq_none_iff.1 c _ (List.mem_ofFn.2 ⟨j, rfl⟩)
    simp only [List.take_of_length_le a.le, fst, id] at this
    rw [if_pos ⟨b, a⟩] at this
    rcases spec j a b with ⟨-, d⟩ | ⟨_, _, d, -⟩
    · exact d
    · cases this.symm.trans d
  | some w =>
    obtain rfl : u = w := congrArg (Option.getD · (0, 0)) c
    obtain ⟨_, m, z⟩ := List.exists_of_findSome?_eq_some c
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 m
    simp only [id, Option.ite_none_right_eq_some] at z
    obtain ⟨⟨b, a⟩, z⟩ := z
    simp only [List.take_of_length_le a.le, fst] at b z
    rcases spec j a b with ⟨d, -⟩ | ⟨_, x, d, -, i, w⟩
    · cases z.symm.trans d
    · cases z.symm.trans d; exact .inl ⟨x, List.mem_reverse.2 i, w⟩
theorem fixed_target (pf : F → Fin n → k.Pos × k.Proof) (A : Owner X k Salt F) :
    fixed g ((challenge (th (oracle e))).run ((follows e pf).run A) ()) = (unif Salt).bind fun s =>
    (lawWith (play g s) (A ()) none).bind fun r => r.2.elim (.pure False) fun m =>
      fixed g ((challenge (th (oracle e))).last (named e g m.1 s m.2 (pf r.1)) (s, targets e g s m.2, true)) := by
  rw [Code.run, fixed_bind]
  show (fixed g ((fun P => ((), P, [], false)) <$> sample (unif Salt))).bind _ = _
  rw [fixed_map, fixed_sample]
  refine (PMF.bind_map ..).trans (congrArg _ (funext fun s => ?_))
  simp only [Function.comp, fixed_bind]
  refine (congrArg (PMF.bind · fun a => fixed g ((challenge (th (oracle e))).last a.1 a.2)) ((fixed_serve g _ _ _).trans <| law_around (K := chal e g) (g := g) (s := s) (u₀ := (s, [], false))
    (t := fun m => (m.1, s, root (M := Id) (nar (fun p => g (e p)) s) join k.h m.2, targets e g s m.2)) (u := fun m => (s, targets e g s m.2, true))
    (fun x w => (law_left e g (call x) w).trans (PMF.pure_map ..)) (fun m => ?_) A)).trans ?_
  · rw [lawWith_seq, sim_root (simDesk e g s) (T' := mark (nar (fun p => g (e p)) s)) (fun a x l l₀ => ?_), PMF.pure_bind]
    swap; · exact (PMF.pure_bind ..).trans rfl
    simp only [List.append_nil, show (root (mark _) join k.h m.2).1 = _ from sub_fst ..]; exact PMF.pure_bind ..
  · refine (PMF.bind_bind ..).trans (congrArg _ (funext fun ⟨f, o⟩ => ?_))
    cases o with
    | none => exact PMF.pure_bind ..
    | some m =>
      have := sim_each (Sim.fixed g) (n := n) fun j => (Sim.fixed g).map (fun t : Half × List (Pt k Salt Msg) =>
        if t.1 = root (M := Id) (nar (fun p => g (e p)) s) join k.h m.2 ∧ (pf f j).2.2.length = k.h then stray (targets e g s m.2) t.2 else none)
        (sim_top _ (sim_logged e g) m.1 s (pf f j).1 ((pf f j).2.1, (pf f j).2.2.take k.h) [])
      simp only [Option.elim, law_left, fixed_bind, show fixed g _ = _ from this, each_pure',
        PMF.pure_bind, fixed_pure, PMF.pure_map, List.nil_append]
      exact PMF.pure_bind ..
/-- A second input wins SM-TCR. -/
theorem second_wins {s : Salt} {v : k.Heads} {u : Addr × Node} (h : ∃ x, (u.1, x) ∈ targets e g s v ∧ u.2 ≠ x ∧
    nar (fun p => g (e p)) s u.1 u.2 = nar (fun p => g (e p)) s u.1 x) (l : PMF Prop) :
    l True ≤ fixed g ((challenge (th (oracle e))).last u (s, targets e g s v, true)) True := by
  have N : ((targets e g s v).map Prod.fst).Nodup := by
    rw [List.map_reverse, List.nodup_reverse]; exact nodup_points _ _ _ _ (h_le k)
  obtain ⟨x, d, n, q⟩ := h
  rw [fixed_last (sim_th _ (sim_oracle e g))]
  exact (PMF.coe_le_one ..).trans (le_of_eq (if_pos (eq_true ⟨x, d, N, n, q⟩).symm).symm)
omit [Fintype Salt] [Nonempty Salt] in
theorem mean_play_le {ν : PMF Salt} {L : Salt → PMF α} {f f₁ f₂ : Salt → α → PMF Prop}
    (h : ∀ s a, f s a True ≤ f₁ s a True + f₂ s a True) : (ν.bind fun s => (L s).bind (f s)) True ≤
      (ν.bind fun s => (L s).bind (f₁ s)) True + (ν.bind fun s => (L s).bind (f₂ s)) True := by
  simp only [← mean_ind_true, mean_bind, ← mean_add] at h ⊢
  exact mean_mono _ fun s _ => mean_mono _ fun a _ => h s a
theorem forks_le (E A) (hE : Tabled E All) : forks (oracle e) E A ≤
    collision E (oracle e) ((toCollision e).run A ()) + smtcr E (th (oracle e)) ((toTarget e).run A) :=
  tabled_le₂ hE fun g => by
    have H := sim_oracle e g
    rw [fixed_collision, toTarget, fixed_target, toCollision, desk, fixed_around (unif Salt) g
      (t := fun s m => audit (M := Id) (fun p => g (e p)) m.1 m.2 s) (fun s m => by rw [fixed_map, sim_audit _ H, PMF.pure_map]),
      show (fun ρ _ => (·, ρ) <$> sample (unif Salt)) = fun (ρ : Str k.own) (_ : k.Heads) =>
        (sample (unif Salt) >>= fun s => pure (s, ρ) : Prog X (Nodes X) _) from rfl,
      fixed_around (unif Salt) g (t := fun _ m => m.1) (fun _ _ => rfl)]
    simp only [PMF.bind_bind]
    refine mean_play_le fun s ⟨f, o⟩ => ?_
    cases o with
    | none => simp [PMF.pure_apply]
    | some m =>
      simp only [Option.elim, clash]
      rw [sim_forked _ H, fixed_compare _ (sim_head _ (sim_logged e g) _ _ _) (sim_head _ (sim_logged e g) _ _ _), PMF.pure_bind]
      by_cases F : forked (M := Id) (fun p => g (e p)) (audit (M := Id) (fun p => g (e p)) m.1 m.2 s) f
      swap; · simp [PMF.pure_apply, F]
      rcases named_spec e g m.1 s m.2 ![(f.1, f.2.1), (f.1, f.2.2)] with c | c
      · exact (second_wins e g c _).trans le_add_self
      obtain ⟨d, d'⟩ := c 0 F.1
      obtain ⟨b, b'⟩ := c 1 F.2.1
      obtain ⟨w, hw, hc, -⟩ := (meet_head _ m.1 f.1 f.2.1.1 f.2.2.1).collides (by rw [head_fst, head_fst]; exact d.trans b.symm)
        fun t => F.2.2 (Prod.ext t (d'.trans b'.symm))
      exact (pure_true_le fun _ => getD_collides hw hc).trans le_self_add
theorem calls_left {Q' : Type} {R' : Q' → Type} {p : Prog X (Nodes X) α} {n} (h : Law.Calls All p n) :
    Law.Calls Sum.isLeft (left p : Prog (X ⊕ Q') (Two _ R') α) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_left_none {Q' : Type} {R' : Q' → Type} {o : X ⊕ Q' → Bool} (ho : ∀ x, o (.inl x) = false) (p : Prog X (Nodes X) α) :
    Law.Calls o (left p : Prog (X ⊕ Q') (Two _ R') α) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [ho], fun r => Law.calls_mono (ih r) (Nat.zero_le _)⟩
theorem adds_collision : Adds (toCollision e) Sum.isLeft All (2 * k.L) := by
  refine adds_of ?_ ?_ trivial ?_
  · rintro (x | m) s h; exacts [⟨call x, plain_call _ rfl, rfl⟩, by cases h]
  · rintro (x | m) (_ | s) h; exacts [absurd rfl h, absurd rfl h, fun _ _ => trivial, trivial]
  · rintro f (_ | s); · trivial
    exact Law.calls_mono (calls_compare _ (cost_head _ (cost_logged e) _ _ _) (cost_head _ (cost_logged e) _ _ _)) (by omega)
omit [Fintype Salt] [Nonempty Salt] in
theorem adds_follows (pf : F → Fin n → k.Pos × k.Proof) : Adds (follows e pf) Sum.isLeft Sum.isLeft (n * (k.L + k.h + 1)) := by
  refine adds_of ?_ ?_ trivial ?_
  · rintro (x | m) s h; exacts [⟨left (call x), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩, by cases h]
  · rintro (x | m) (_ | s) h
    · exact absurd rfl h
    · exact absurd rfl h
    · refine Law.calls_map.2 (Law.calls_mono (calls_seq ((Cost.state _ _ Sum.isLeft).node (a := 0) (b := 0)
        (fun _ _ _ _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _ _) (b := 0)
        fun _ => ⟨le_rfl, fun _ => trivial⟩) (by simp))
    · trivial
  · rintro f (_ | s); · trivial
    exact calls_left ((Cost.calls _ All).bind_pure (cost_each (Cost.calls _ All) fun _ =>
      Law.calls_map.2 (cost_top (Cost.state _ _ All) (cost_logged e) _ _ _ _ _)))
omit [Fintype Salt] [Nonempty Salt] in
theorem adds_target : Adds (toTarget e) Sum.isLeft Sum.isLeft (2 * (k.L + k.h + 1)) := adds_follows e _
omit [Fintype Salt] [Nonempty Salt] in
theorem calls_around {G β τ : Type} {RG : G → Type} {ask : X → Prog G RG Node} {read : _ → _ → Prog G RG (Salt × τ)} {b : β} {last}
    {c : G → Bool} {n : ℕ} (ha : ∀ x, Law.Calls c (ask x) 0) (hr : ∀ ρ v, Law.Calls c (read ρ v) n)
    (hl : ∀ t f, Law.Calls c (last t f) 0) (A : Owner X k Salt F) : Law.Calls c ((around ask read b last).run A ()) n := by
  have (p : Prog _ (Desk X k Salt) F) : ∀ o : Option (Salt × τ),
      Law.Calls c (p.serve (hst ask read) o >>= lst b last) (o.elim n fun _ => 0) := by
    induction p with
    | ret a => rintro (_ | s); exacts [trivial, hl _ _]
    | draw p k ih => exact fun o b _ => ih b o
    | ask x k ih =>
      intro o
      rw [serve_ask]
      rcases x with x | m
      · rw [host_inl, bind_map_left]; exact Law.calls_mono (calls_seq (ha x) fun _ => ih _ o) (by omega)
      · cases o with
        | none => rw [host_none, bind_map_left]; exact calls_seq (hr _ _) fun r => ih _ (some r)
        | some s => exact ih _ (some s)
  exact this (A ()) none
theorem reduces : Reduces := fun X Salt Msg _ _ k e => by
  refine ⟨forks_le e, fun A => calls_around (fun x => calls_left_none (fun _ => rfl) _) (fun ρ v => ?_)
    (fun _ _ => calls_left_none (fun _ => rfl) _) A, adds_collision e, adds_target e⟩
  refine Law.calls_mono (calls_seq ((Cost.state _ _ _).node (a := 1) (b := 1)
    (fun _ _ _ _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _ _) (b := 0)
    fun _ => ⟨le_rfl, fun _ => trivial⟩) ?_
  have := Nat.two_pow_pos k.h
  rw [pow_succ]; omega
end Vrf.Hash.Audit
