import Vrf.Vole.AesHide.Proof.Shape
import Vrf.Vole.AesHide.Proof.Games
import Vrf.Vole.AesHide.Proof.Good
/-! # Steps that keep a state good -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {σ G : Type} {RG : G → Type} (E : Env G RG) (t : ℕ) (g : (z : Z P) → V P z)

def State.add (u : State P σ) (s : P.St) (m : Option (Made P)) : State P σ := { u with made := (s, m) :: u.made }
theorem install_none (p : Plan P) (h : Dg) (z : Z P) :
    (faker P).install p h z = none ↔ ¬ Hi h z ∧ ∀ i, z ≠ .inl (.delta h i) := by
  rcases z with z | z | ⟨k, x⟩
  · cases z with
    | delta h' i =>
      refine Iff.trans (b := h' ≠ h) (by simp only [faker]; split <;> simp [*]) ⟨fun e => ⟨fun ⟨_, x⟩ => Sum.inl_ne_inr x,
        fun _ x => e (Pt.delta.inj (Sum.inl.inj x)).1⟩, fun e x => e.2 i (by rw [x])⟩
    | _ => exact iff_of_true rfl ⟨fun ⟨_, x⟩ => Sum.inl_ne_inr x, fun _ x => nomatch Sum.inl.inj x⟩
  · exact iff_of_true rfl ⟨fun ⟨_, x⟩ => Sum.inl_ne_inr (Sum.inr.inj x), fun _ x => Sum.inr_ne_inl x⟩
  · refine Iff.trans (b := k ≠ h) (by simp only [faker]; split <;> simp [*]) ⟨fun e => ⟨fun ⟨_, x⟩ =>
      e (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj x))).1, fun _ x => Sum.inr_ne_inl x⟩, fun e x' => e.1 ⟨x, by rw [x']⟩⟩
theorem set_none (u : State P σ) (z : Z P) :
    (system P t).set (u.sim t) z = none ↔ ∀ m ∈ u.ms, ¬ Hi m.h z ∧ ∀ i, z ≠ .inl (.delta m.h i) := by
  refine List.findSome?_eq_none_iff.trans ⟨fun h m hm => ?_, fun h y hy => ?_⟩
  · obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hm
    have := h _ (List.mem_map.2 ⟨y, hy, rfl⟩)
    rw [e] at this
    exact (install_none m.plan m.h z).1 this
  · obtain ⟨⟨s, _ | m⟩, hy', rfl⟩ := List.mem_map.1 hy
    · rfl
    · exact (install_none m.plan m.h z).2 (h m (List.mem_filterMap.2 ⟨(s, some m), hy', rfl⟩))
theorem hi_of_cell {e : Σ z, V P z} {h x y} (c : cell e = .hi h x y) : Hi h e.1 := by
  rcases e with ⟨z | ⟨k, f, x⟩ | ⟨k, f, x⟩, y⟩
  · cases c
  · cases f <;> cases c
  · cases f <;> exact ⟨_, by rw [(Cell.hi.inj c).1]⟩
theorem seen_hi {D : Log (V P)} {e} (he : e ∈ D) {h} (x : Hi h e.1) : Seen D h := by
  obtain ⟨z, v⟩ := e; obtain ⟨x, rfl⟩ := x; exact ⟨_, he, List.mem_singleton.2 rfl⟩
theorem Seen.mono {D D' : Log (V P)} (h : ∀ e ∈ D, e ∈ D') {d} (s : Seen D d) : Seen D' d := s.imp fun e x => ⟨h e x.1, x.2⟩

namespace Good
variable {u u' : State P σ} {D : Log (V P)} (h : Good u D)
include h
theorem state (m : u'.made = u.made) (a : ∀ e ∈ u.asked, e ∈ u'.asked) (s : ∀ x ∈ u.b.salted, x ∈ u'.b.salted)
    (l : ∀ x ∈ u.b.L, x ∈ u'.b.L) (p : ∀ s ∈ u'.b.proved, ∃ y ∈ u.made, y.1 = s) : Good u' D := by
  have e : u'.ms = u.ms := congrArg (List.filterMap _) m
  exact ⟨by rw [State.Stuck, m]; exact h.whole, m ▸ h.named, e ▸ fun x hx => ⟨(h.valid x hx).1, l _ (h.valid x hx).2⟩, e ▸ h.clear,
    e ▸ h.seen, e ▸ h.beside, fun e he x => a e (h.asked e he x), fun e he x y => (h.salts e he x y).imp (s x) (m ▸ id), m ▸ p⟩
theorem grow {X : Log (V P)} (a : ∀ e ∈ X, e ∈ u.asked ∧ (system P t).set (u.sim t) e.1 = none ∧
    ∀ s, e.1 = .inl (.salt s) → s ∈ u.b.salted ∨ ∃ y ∈ u.made, y.1 = s) : Good u (X ++ D) :=
  ⟨h.whole, h.named, h.valid, fun m hm e he => (List.mem_append.1 he).elim (fun he =>
      have := (set_none t u e.1).1 (a e he).2.1 m hm; ⟨fun _ _ c => this.1 (hi_of_cell c), this.2⟩) (h.clear m hm e),
    fun m hm => (h.seen m hm).imp (.mono fun _ => List.mem_append_right _) (.mono fun _ => List.mem_append_right _), h.beside,
    fun e he x => (List.mem_append.1 he).elim (fun he => (a e he).1) (h.asked e · x),
    fun e he => (List.mem_append.1 he).elim (fun he => (a e he).2.2) (h.salts e), h.proved⟩
end Good
theorem served_stale (b : Both P σ) (s w π) : b.stale → (b.served s w π).stale := by
  unfold Both.served; split
  · exact .inl
  · exact id
theorem check_b (u : State P σ) (s w π D) : ∀ r ∈ (run g (u.check t s w π) D).support,
    r.1.2.b = u.b.served s w π ∧ r.1.2.made = u.made := by
  intro r hr
  rcases π with _ | π
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩
  · rw [run_check t g u s w π (noDraw_verify s π)] at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩
theorem check_stale (u : State P σ) (s w π D) : ∀ r ∈ (run g (u.check t s w (some π)) D).support,
    r.1.2.b.stale ↔ u.b.stale ∨ s ∈ u.b.salted ∧ s ∉ u.b.proved := fun r hr => by rw [(check_b t g u s w _ D r hr).1]; rfl
/-- The verifier's run, from a state that is good once the verifier's queries are listed. -/
theorem keep_check (u : State P σ) (s w) (π : Proof (ops P)) {D} (hs : ∃ y ∈ u.made, y.1 = s)
    (h : Good { u with b := u.b.served s w (some π), asked := trace (u.over t g) ((ops P).verify s π) ++ u.asked } D) :
    ∀ r ∈ (run g (u.check t s w (some π)) D).support, Good r.1.2 r.2 ∧ r.2.length ≤ D.length + nvHide P := by
  intro r hr
  rw [run_check t g u s w π (noDraw_verify s π)] at hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  refine ⟨h.grow t fun e he => ?_, ?_⟩
  · have := (mem_trace_patch g _ _ _).1 he
    exact ⟨List.mem_append_left _ this.1, this.2, fun s' es => .inr (salt_verify _ s π e this.1 s' es ▸ hs)⟩
  · have := (length_trace_patch g ((system P t).set (u.sim t)) ((ops P).verify s π) u.asked).trans (length_trace _ (calls_verify s π))
    rw [List.length_append, add_comm]; exact Nat.add_le_add_left this _

variable (u : State P E.σ) (D : Log (V P)) {s : P.St} {w : Bits P.S.Wit}
theorem keep_refused (h : ¬ (system P t).Admits u.b.L s w) : run g (step E t (.prove s w) u) D = .pure ((none, u), D) := by
  rw [step, if_neg h]; rfl
theorem step_again (h : (system P t).Admits u.b.L s w) {y} (f : u.made.find? (fun y => decide (y.1 = s)) = some y) :
    step E t (.prove s w) u = u.check t s w (y.2.map Made.π) := by rw [step, if_pos h, f]
theorem step_new (h : (system P t).Admits u.b.L s w) (f : u.made.find? (fun y => decide (y.1 = s)) = none) :
    run g (step E t (.prove s w) u) D =
      (run g (fake s w) D).bind fun r => run g ((u.add s r.1).check t s w (r.1.map Made.π)) r.2 := by
  rw [step, if_pos h, f]; exact lawWith_seq _ _ _ _
theorem stale_step (c) : ∀ r ∈ (run g (step E t c u) D).support, u.b.stale → r.1.2.b.stale := by
  intro r hr st
  rcases c with x | z | ⟨s, w⟩
  · rw [step, run, lawWith_map, lawWith_sample, PMF.map_comp] at hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact st
  · rw [run_hash] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact st
  · by_cases h : (system P t).Admits u.b.L s w
    · rcases f : u.made.find? (fun y => decide (y.1 = s)) with _ | y
      · rw [step_new E t g u D h f] at hr
        obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        rw [(check_b t g _ s w _ _ r hr).1]; exact served_stale _ _ _ _ st
      · rw [step_again E t u h f] at hr
        rw [(check_b t g _ s w _ _ r hr).1]; exact served_stale _ _ _ _ st
    · rw [keep_refused E t g u D h] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact st
variable {u D}
theorem keep_other (h : Good u D) (x) : ∀ r ∈ (run g (step E t (.other x) u) D).support,
    Good r.1.2 r.2 ∧ r.1.2.made = u.made ∧ r.2.length ≤ D.length + 0 := by
  intro r hr
  rw [step, run, lawWith_map, lawWith_sample, PMF.map_comp] at hr
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨h.state rfl (fun _ => id) (fun _ => id) (fun _ => id) h.proved, rfl, le_rfl⟩
theorem keep_hash (h : Good u D) (z) : ∀ r ∈ (run g (step E t (.hash z) u) D).support,
    Good r.1.2 r.2 ∧ r.1.2.made = u.made ∧ r.2.length ≤ D.length + 1 := by
  intro r hr
  rw [run_hash] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  have k : trace g (u.patched t z) = [] ∨ (system P t).set (u.sim t) z = none ∧ trace g (u.patched t z) = [⟨z, u.over t g z⟩] := by
    unfold State.patched State.over
    cases (system P t).set (u.sim t) z
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl
  have h' : Good { u with b := { u.b with salted := salted z ++ u.b.salted }, asked := ⟨z, u.over t g z⟩ :: u.asked } D :=
    h.state rfl (fun _ => .tail _) (fun _ => List.mem_append_right _) (fun _ => id) h.proved
  refine ⟨h'.grow t fun e he => ?_, rfl, ?_⟩
  · rcases k with k | ⟨n, k⟩ <;> rw [k] at he
    · cases he
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.head _, n, fun s es => .inl (List.mem_append_left _ (by obtain rfl : z = _ := es; exact .head _))⟩
  · rcases k with k | ⟨-, k⟩ <;> simp [k]
theorem keep_again (h : Good u D) (a : (system P t).Admits u.b.L s w) {y} (f : u.made.find? (fun y => decide (y.1 = s)) = some y) :
    ∀ r ∈ (run g (step E t (.prove s w) u) D).support,
      Good r.1.2 r.2 ∧ r.1.2.made = u.made ∧ r.2.length ≤ D.length + nvHide P := by
  intro r hr
  rw [step_again E t u a f] at hr
  have hy : y ∈ u.made ∧ y.1 = s := ⟨List.mem_of_find?_eq_some f, by simpa using List.find?_some f⟩
  obtain ⟨s', _ | m⟩ := y
  · exact (h.whole ⟨_, hy.1, rfl⟩).elim
  · have := keep_check t g u s w m.π ⟨_, hy⟩ (h.state rfl (fun _ => List.mem_append_right _) (fun _ => id) (fun _ => .tail _)
      fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ⟨_, hy⟩) (h.proved x)) r hr
    exact ⟨this.1, (check_b t g _ s w _ _ r hr).2, this.2⟩
end Vrf.Vole.Cipher
