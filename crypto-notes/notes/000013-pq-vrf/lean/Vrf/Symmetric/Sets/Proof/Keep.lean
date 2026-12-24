import Vrf.Symmetric.Sets.Proof.Last
import Vrf.Vole.AesHide.Proof.KeepNew
/-! # Steps that keep a state good -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {σ G : Type} {RG : G → Type} {κ v : ℕ} {ρ : ℝ} (g : (z : Z F) → V F z)

theorem install_none {a : F.I} (m : Kept a) (z : Z F) : install m z = none ↔ ¬ Hi m.h z ∧ ∀ i, z ≠ .inl (.delta m.h i) := by
  rcases z with z | z | ⟨k, x⟩
  · cases z with
    | delta h' i =>
      refine Iff.trans (b := h' ≠ m.h) (by simp only [install]; exact ⟨fun e x => (by rw [if_pos x] at e; cases e), fun e => if_neg e⟩) ⟨fun e => ⟨fun ⟨_, x⟩ => Sum.inl_ne_inr x,
        fun _ x => e (Pt.delta.inj (Sum.inl.inj x)).1⟩, fun e x => e.2 i (by rw [x])⟩
    | _ => exact iff_of_true rfl ⟨fun ⟨_, x⟩ => Sum.inl_ne_inr x, fun _ x => nomatch Sum.inl.inj x⟩
  · exact iff_of_true rfl ⟨fun ⟨_, x⟩ => Sum.inl_ne_inr (Sum.inr.inj x), fun _ x => Sum.inr_ne_inl x⟩
  · refine Iff.trans (b := k ≠ m.h) (by simp only [install]; exact ⟨fun e x => (by rw [if_pos x] at e; cases e), fun e => if_neg e⟩) ⟨fun e => ⟨fun ⟨_, x⟩ =>
      e (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj x))).1, fun _ x => Sum.inr_ne_inl x⟩, fun e x' => e.1 ⟨x, by rw [x']⟩⟩
theorem set_none (u : State F σ) (z : Z F) : u.set z = none ↔ ∀ m ∈ u.ms, ¬ Hi m.2.1.h z ∧ ∀ i, z ≠ .inl (.delta m.2.1.h i) := by
  refine ⟨fun h m hm => (install_none (plain m.2) z).1 ?_, fun h => Option.eq_none_iff_forall_ne_some.2 fun y e => ?_⟩
  · obtain ⟨y, hy, hm⟩ := List.mem_flatMap.1 hm
    exact List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h _ (List.mem_map.2 ⟨y, hy, rfl⟩)) _ (List.mem_map.2 ⟨_, mem_items.1 hm, rfl⟩)
  · obtain ⟨m, hm, e⟩ := set_some e
    rw [(install_none (plain m.2) z).2 (h m hm)] at e; cases e
theorem seen_hi {D : Log (V F)} {e} (he : e ∈ D) {h} (x : Hi h e.1) : Seen D h := by
  obtain ⟨z, v⟩ := e; obtain ⟨x, rfl⟩ := x; exact ⟨_, he, List.mem_singleton.2 rfl⟩
theorem Seen.mono {D D' : Log (V F)} (h : ∀ e ∈ D, e ∈ D') {d} (s : Seen D d) : Seen D' d := s.imp fun e x => ⟨h e x.1, x.2⟩
theorem Covers.grow {x : Item F} {D e} (h : Covers x D e) (X) : Covers x (X ++ D) e := fun g a => h g ((agrees_append g).1 a).2
theorem Good.state {c c' : Core F} {D} (h : Good c D) (m : c'.ms = c.ms) (s : ∀ x ∈ c.salted, x ∈ c'.salted) (l : ∀ x ∈ c.L, x ∈ c'.L)
    (a : ∀ e, (e ∈ c.asked ∨ ∃ x ∈ c.pend, Covers x D e) → e ∈ c'.asked ∨ ∃ x ∈ c'.pend, Covers x D e) : Good c' D :=
  ⟨m ▸ fun x hx => ⟨(h.valid x hx).1, l _ (h.valid x hx).2⟩, m ▸ h.clear, m ▸ h.seen, m ▸ h.beside, m ▸ h.apart,
    fun e he x => a e (h.asked e he x), fun e he x y z => (h.salts e he x y z).imp (s y) (m ▸ id)⟩
theorem Good.grow {u : State F σ} {D X : Log (V F)} (h : Good u.core D) (a : ∀ e ∈ X, e ∈ u.asked ∧ u.set e.1 = none ∧
    ∀ b s, e.1 = .inl (.salt b s) → s ∈ u.b.salted ∨ ∃ m ∈ u.ms, m.1 = b ∧ m.2.1.s = s) : Good u.core (X ++ D) :=
  ⟨h.valid, fun m hm e he => (List.mem_append.1 he).elim (fun he => (set_none u e.1).1 (a e he).2.1 m hm) (h.clear m hm e),
    fun m hm => (h.seen m hm).imp (.mono fun _ => List.mem_append_right _) (.mono fun _ => List.mem_append_right _), h.beside, h.apart,
    fun e he x => (List.mem_append.1 he).elim (fun he => .inl (a e he).1) fun he => (h.asked e he x).imp_right nofun,
    fun e he => (List.mem_append.1 he).elim (fun he => (a e he).2.2) (h.salts e)⟩

/-! ## The verifier's calls -/
def Under (k : Dg) (z : Z F) : Prop := Lo z ∨ Hi k z
theorem Under.ne {k} {z : Z F} (h : Under k z) (y) : z ≠ .inl y := by
  rintro rfl; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
theorem Under.hi {k k'} {z : Z F} (h : Under k z) (h' : Hi k' z) : k = k' := by
  obtain ⟨_, rfl⟩ := h'; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; rfl
theorem hi_spot {a : F.I} {k z} (h : Cipher.Hi k z) : Hi k (spot a z) := by obtain ⟨x, rfl⟩ := h; exact ⟨x, rfl⟩
theorem under_recover (x : Item F) : ∀ e ∈ trace g (recover x), Under x.2.1.σ e.1 := fun e h => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (trace_on _ g _ ▸ h)
  exact (Cipher.under_recover _ _ _ e he).imp (fun ⟨x, q⟩ => ⟨x, congrArg (spot _) q⟩) hi_spot
theorem mem_check {s : F.St} {π : F.Proofs} {e} : e ∈ trace g (check s π) ↔ ∃ a, ∃ p ∈ π a, e ∈ trace g (inSet a ((ops _).verify s p)) := by
  rw [show trace g (check s π) = _ from trace_map .., mem_trace_all]
  refine exists_congr fun a => ?_
  cases π a <;> simp
theorem salt_check {s : F.St} {π : F.Proofs} {e} (h : e ∈ trace g (check s π)) {a s'} (q : e.1 = .inl (.salt a s')) : s' = s ∧ ∃ p, p ∈ π a := by
  obtain ⟨b, p, hp, h⟩ := (mem_check g).1 h
  obtain ⟨⟨z, y⟩, he, rfl⟩ := List.mem_map.1 (trace_on _ g _ ▸ h)
  rcases z with z | z
  · cases z <;> cases q
    exact ⟨salt_verify (P := F.P a) _ s p _ he _ rfl, p, hp⟩
  · cases q
theorem calls_check (ok : F.Ok κ v ρ) (s : F.St) (π : F.Proofs) : Law.Calls (fun _ => true) (check s π) (card F.I * v) :=
  Law.calls_map.2 (Law.calls_map.2 ((Hop.calls_each fun a => by
    dsimp only; cases π _; exacts [trivial, calls_on _ (Law.calls_mono (calls_verify (P := F.P _) s _) (ok.calls _))])))
theorem mem_proofs {l : Lot F} {a p} (h : p ∈ l.batch.proofs a) : ∃ m, ⟨a, m⟩ ∈ l.items := by
  obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨⟨b, o⟩, hm, e⟩ := List.mem_map.1 (show _ ∈ l.batch from List.of_mem_dlookup (Option.join_eq_some_iff.1 hk))
  obtain rfl : b = a := congrArg Sigma.fst e
  cases o with
  | none => exact nomatch eq_of_heq (Sigma.mk.inj e).2
  | some m => exact ⟨m, mem_items.2 hm⟩
theorem proofs_mem {l : Lot F} (h : l.map (·.1) = univ.toList) {x} (hx : x ∈ l.items) : x.2.1.π ∈ l.batch.proofs x.1 := by
  have nd : List.NodupKeys l.batch := by
    rw [List.NodupKeys, List.keys, Lot.batch, List.map_map]; exact (show l.map (·.1) = _ from h) ▸ nodup_toList _
  rw [Batch.proofs, Option.mem_def.1 (List.mem_dlookup nd (List.mem_map.2 ⟨_, mem_items.1 hx, rfl⟩))]; rfl
theorem audit_b (u : State F σ) (s w π D) : ∀ r ∈ (run g (u.audit s w π) D).support, r.1.2.b = u.b.served s w ∧ r.1.2.made = u.made := by
  intro r hr
  rw [run_audit] at hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩
/-- The verifier's run on the proofs of the lot y, where the proofs in pend belong to y. -/
theorem keep_audit (ok : F.Ok κ v ρ) (u : State F σ) (w) {y} (hy : y ∈ u.made) {D pend} (ag : Agrees g D) (hp : ∀ x ∈ pend, x ∈ y.2.items)
    (h : Good { u.core with L := (y.1, w) :: u.b.L, pend := pend } D) (whole : ¬ u.Stuck)
    (named : ∀ y ∈ u.made, y.2.map (·.1) = univ.toList ∧ ∀ m ∈ y.2.items, m.2.1.s = y.1) (proved : ∀ s ∈ u.b.proved, ∃ y ∈ u.made, y.1 = s) :
    ∀ r ∈ (run g (u.audit y.1 w y.2.batch.proofs) D).support, Fine r.1.2 r.2 ∧ r.2.length ≤ D.length + card F.I * v := by
  intro r hr
  rw [run_audit] at hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  have mem {x} (hx : x ∈ y.2.items) : x ∈ u.ms := List.mem_flatMap.2 ⟨y, hy, hx⟩
  refine ⟨⟨Good.grow (h.state rfl (fun _ => id) (fun _ => id) ?_) fun e he => ?_, whole, named,
    List.forall_mem_cons.2 ⟨⟨y, hy, rfl⟩, proved⟩⟩, ?_⟩
  · rintro e (a | ⟨x, hx, c⟩)
    · exact .inl (List.mem_append_right _ a)
    obtain ⟨c₁, c₂⟩ := c g ag
    have free (z) (q : Under x.2.1.σ z ∨ ∃ a s, z = .inl (.salt a s)) : u.atop g z = g z := by
      rw [State.atop, (set_none u z).2 fun m hm => ?_]; · rfl
      rcases q with q | ⟨_, _, rfl⟩
      · exact ⟨fun q' => h.apart x (mem (hp x hx)) m hm (q.hi q'), fun _ => q.ne _⟩
      · exact ⟨fun ⟨_, q⟩ => Sum.inl_ne_inr q, fun _ q => nomatch Sum.inl.inj q⟩
    rw [← (trace_congr g _ fun e he => free _ (.inl (under_recover g x e he))).2, trace_on] at c₂
    refine .inl (List.mem_append_left _ ((mem_check _).2 ⟨x.1, _, proofs_mem (named y hy).1 (hp x hx), ?_⟩))
    obtain ⟨p, q⟩ := (trace_recover (π := x.2.1.π) (val_regrow (view x.1 (u.atop g)) x.2.1.σ ..)).2
    rw [trace_on, trace_verify (O := ops (F.P x.1)) (st := y.1) (σ := x.2.1.σ) ((val_call _ _).trans
      ((free _ (.inr ⟨_, _, rfl⟩)).trans ((named y hy).2 x (hp x hx) ▸ c₁))) q]
    exact List.map_subset _ (fun _ q => List.mem_append_right _ (List.mem_append_left _ q)) c₂
  · have := (mem_trace_patch g _ _ _).1 he
    refine ⟨List.mem_append_left _ this.1, this.2, fun b s es => .inr ?_⟩
    obtain ⟨rfl, p, q⟩ := salt_check _ this.1 es
    obtain ⟨m, hm⟩ := mem_proofs q
    exact ⟨_, mem hm, rfl, (named y hy).2 _ hm⟩
  · have := (length_trace_patch g u.set (check y.1 y.2.batch.proofs) u.asked).trans (length_trace _ (calls_check ok ..))
    rw [List.length_append, add_comm]; exact Nat.add_le_add_left this _

variable (E : Env G RG) {u : State F E.σ} {D : Log (V F)}
theorem stale_step (c) : ∀ r ∈ (run g (step E c u) D).support, u.b.stale → r.1.2.b.stale := by
  intro r hr st
  rcases c with x | z | ⟨s, w⟩
  · rw [step, run, lawWith_map, lawWith_sample, PMF.map_comp] at hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact st
  · rw [run_hash] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact st
  · rw [step] at hr
    split at hr
    · split at hr
      · rw [(audit_b g _ s w _ _ r hr).1]; exact .inl st
      · rw [run, lawWith_seq] at hr
        obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [(audit_b g _ s w _ _ r hr).1]; exact .inl st
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact st
theorem keep_other (h : Fine u D) (x) : ∀ r ∈ (run g (step E (.other x) u) D).support,
    Fine r.1.2 r.2 ∧ r.1.2.made = u.made ∧ r.2.length ≤ D.length + 0 := by
  intro r hr
  rw [step, run, lawWith_map, lawWith_sample, PMF.map_comp] at hr
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨⟨h.good, h.whole, h.named, h.proved⟩, rfl, le_rfl⟩
theorem keep_hash (h : Fine u D) (z) : ∀ r ∈ (run g (step E (.hash z) u) D).support,
    Fine r.1.2 r.2 ∧ r.1.2.made = u.made ∧ r.2.length ≤ D.length + 1 := by
  intro r hr
  rw [run_hash] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  have k : trace g (u.patched z) = [] ∨ u.set z = none ∧ trace g (u.patched z) = [⟨z, u.atop g z⟩] := by
    unfold State.patched State.atop
    cases u.set z
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl
  refine ⟨⟨Good.grow (h.good.state rfl (fun _ => List.mem_append_right _) (fun _ => id) fun _ => .imp_left (.tail _)) fun e he => ?_,
    h.whole, h.named, h.proved⟩, rfl, ?_⟩
  · rcases k with k | ⟨n, k⟩ <;> rw [k] at he
    · cases he
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.head _, n, fun _ s es => .inl (List.mem_append_left _ (by obtain rfl : z = _ := es; exact .head _))⟩
  · rcases k with k | ⟨-, k⟩ <;> simp [k]
end Vrf.Symmetric.Sets
