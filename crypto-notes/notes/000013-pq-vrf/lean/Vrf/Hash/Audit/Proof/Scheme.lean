import Vrf.Hash.Audit.Statement
import Vrf.Hash.Audit.Proof.Tree
import Vrf.Hash.ChainTree.Proof.Bytes
/-! The audited schemes at a fixed hash. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core
variable {X In N Salt Msg α : Type} {k : Kind}

theorem each_pure' {n : ℕ} (v : Fin n → α) : each (M := Id) n v = v := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    show Fin.cons (v 0) (each (M := Id) n fun i => v i.succ) = v
    rw [ih]; exact Fin.cons_self_tail v
section Sims
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M') (C : Cost M)
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_each {n : ℕ} {f : Fin n → M α} {f' : Fin n → M' α} (h : ∀ i, S.rel (f i) (f' i)) : S.rel (each n f) (each n f') := by
  induction n with
  | zero => exact S.pure _
  | succ n ih => exact S.bind (h 0) fun _ => S.bind (ih fun i => h i.succ) fun _ => S.pure _
omit [LawfulMonad M] in
theorem cost_each {n a : ℕ} {f : Fin n → M α} (h : ∀ i, C.le (f i) a) : C.le (each n f) (n * a) := by
  induction n with
  | zero => exact C.mono (C.pure _) (Nat.zero_le _)
  | succ n ih => exact C.mono (C.bind (h 0) fun _ => C.bind_pure (ih fun i => h i.succ)) (by rw [Nat.succ_mul]; omega)
section
variable {T : Addr → In → M N} {T' : Addr → In → M' N} (t : ∀ a x, S.rel (T a x) (T' a x)) (j : N × N ↪ In) (h : ℕ)
include t
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_root (v) : S.rel (root T j h v) (root T' j h v) := S.node (fun _ _ _ _ => t _ _) (fun _ => t _ _) _ _
theorem sim_path (v c) : S.rel (path T j h v c) (path T' j h v c) := S.siblings (fun _ _ _ _ => t _ _) (fun _ => t _ _) _ _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_implied (c x p) : S.rel (implied T j h c x p) (implied T' j h c x p) :=
  S.bind (t _ _) fun _ => S.climb (fun _ _ _ _ => t _ _) _ _ _ _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_accepts [DecidableEq N] (r c π) : S.rel (accepts T j h r c π) (accepts T' j h r c π) :=
  S.ite (S.bind (sim_implied S t j h _ _ _) fun _ => S.pure _) (S.pure _)
end
omit [LawfulMonad M] in
theorem cost_implied {T : Addr → In → M N} (t : ∀ a x, C.le (T a x) 1) (j : N × N ↪ In) (h c x p) :
    C.le (implied T j h c x p) (1 + p.length) :=
  C.mono (C.bind (t _ _) fun _ => C.climb (fun _ _ _ _ => t _ _) _ _ _ _) (by simp)
variable {H : Pt k Salt Msg → M Node} {H' : Pt k Salt Msg → M' Node} (hH : ∀ x, S.rel (H x) (H' x)) (cH : ∀ x, C.le (H x) 1)
section
include hH
theorem sim_th (s a x) : S.rel (th H s a x) (th H' s a x) := S.map _ (hH _)
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_head (ρ p x) : S.rel (head H ρ p x) (head H' ρ p x) := by
  cases k
  · exact hH _
  · exact S.walk (fun _ _ => hH _) _ _
theorem sim_secret (seed p) : S.rel (secret H seed p) (secret H' seed p) := by
  cases k
  · exact S.map _ (hH _)
  · exact S.bind (hH _) (S.walk (fun _ _ => hH _) _)
theorem sim_top (ρ s p π) : S.rel (top H ρ s p π) (top H' ρ s p π) :=
  S.bind (sim_head S hH _ _ _) fun _ => sim_implied S (sim_th S hH s) _ _ _ _ _
theorem sim_opens (pk p π) : S.rel (opens H pk p π) (opens H' pk p π) :=
  S.ite (S.bind (sim_top S hH _ _ _ _) fun _ => S.pure _) (S.pure _)
theorem sim_audit (ρ v s) : S.rel (audit H ρ v s) (audit H' ρ v s) := S.map _ (sim_root S (sim_th S hH s) _ _ _)
theorem sim_forked (pk f) : S.rel (forked H pk f) (forked H' pk f) :=
  S.bind (sim_opens S hH _ _ _) fun _ => S.bind (sim_opens S hH _ _ _) fun _ => S.pure _
end
include cH
omit [LawfulMonad M] in
theorem cost_head (ρ p x) : C.le (head H ρ p x) k.L := by
  cases k
  · exact cH _
  · exact C.mono (C.walk (fun _ _ => cH _) _ _) (by have := p.2.2; omega)
theorem cost_top (ρ s p) (π : k.Proof) : C.le (top H ρ s p (π.1, π.2.take k.h)) (k.L + k.h + 1) :=
  C.mono (C.bind (cost_head C cH _ _ _) fun _ => cost_implied C (fun _ _ => C.map _ (cH _)) _ _ _ _ _) (by simp; omega)
end Sims

variable (g : Pt k Salt Msg → Node)
/-- The narrow hash under one salt. -/
abbrev nar (s : Salt) (a : Addr) (x : Node) : Half := cut 16 (g (.narrow s a x))
theorem opens_iff (pk p π) : opens (M := Id) g pk p π = true ↔ π.2.length = k.h ∧
    implied (M := Id) (nar g pk.2.1) join k.h p.1 (head (M := Id) g pk.1 p π.1) π.2 = pk.2.2 := by
  unfold opens; split
  · exact decide_eq_true_iff.trans (and_iff_right ‹_›).symm
  · exact ⟨fun h => (by cases h), fun h => absurd h.1 ‹_›⟩
theorem accepts_iff [DecidableEq N] (T : Addr → In → N) (j h r c π) :
    accepts (M := Id) T j h r c π = true ↔ π.2.length = h ∧ implied (M := Id) T j h c π.1 π.2 = r := by
  unfold accepts; split
  · exact decide_eq_true_iff.trans (and_iff_right ‹_›).symm
  · exact ⟨fun h => (by cases h), fun h => absurd h.1 ‹_›⟩
theorem head_secret (ρ seed) (p : k.Pos) : head (M := Id) g ρ p (secret (M := Id) g seed p) =
    head (M := Id) g ρ (p.1, k.first) (secret (M := Id) g seed (p.1, k.first)) := by
  cases k with
  | table => rfl
  | chains s =>
    have : p.2.1 < s.L := p.2.2
    show walkI (fun _ y => g (.wide (.step y))) (p.2 + 1) (walkI (fun _ y => g (.wide (.step y))) (s.L - (p.2 + 1)) _) =
      walkI (fun _ y => g (.wide (.step y))) (0 + 1) (walkI (fun _ y => g (.wide (.step y))) (s.L - (0 + 1)) _)
    simp only [walkI_const, ← Function.iterate_add_apply]
    congr 1; omega
theorem meet_head (ρ p x y) : Meet g (head (noted g) ρ p x) (head (noted g) ρ p y) (x = y) := by
  cases k
  · exact (Meet.noted _ _).mono fun e => by injection e with e; injection e
  · exact Meet.walk (pt := fun _ y => Pt.wide (.step y)) (fun _ _ _ e => by injection e with e; injection e) _ _ _
theorem head_fst (ρ p x) : (head (noted g) ρ p x).1 = head (M := Id) g ρ p x := sim_head (Sim.value _) (fun _ => rfl) ρ p x
theorem head_wide (ρ p x) : ∀ u ∈ (head (noted g) ρ p x).2, ∃ w, u = .wide w := by
  cases k
  · exact fun u hu => ⟨_, List.mem_singleton.1 hu⟩
  · show ∀ u ∈ (walk (fun _ y => noted g (.wide (.step y))) (p.2 + 1) x).2, _
    generalize p.2.1 + 1 = j
    induction j generalizing x with
    | zero => simp [walk]
    | succ j ih => intro u hu; rcases List.mem_cons.1 hu with rfl | hu; exacts [⟨_, rfl⟩, ih _ u hu]
/-- Logs of addresses and inputs, as logs of points. -/
def simNarrow (k : Kind) (Msg : Type) (s : Salt) : Sim (Log (Pt k Salt Msg)) (Log (Addr × Node)) where
  rel u w := u.1 = w.1 ∧ u.2 = w.2.map fun z => .narrow s z.1 z.2
  pure _ := ⟨rfl, rfl⟩
  bind := fun {_ _ u w _ _} h k => ⟨by simp [h.1, (k w.1).1], by simp [h.1, h.2, (k w.1).2]⟩
theorem top_snd (ρ s p) (π : k.Proof) : (top (noted g) ρ s p π).2 = (head (noted g) ρ p π.1).2 ++
    (implied (mark (nar g s)) join k.h p.1 (head (M := Id) g ρ p π.1) π.2).2.map fun z => .narrow s z.1 z.2 := by
  rw [top, Log.bind_snd, head_fst, (sim_implied (simNarrow k Msg s) (T' := mark (nar g s)) (fun _ _ => ⟨rfl, rfl⟩) _ _ _ _ _).2]
theorem stray_top (T : List (Addr × Node)) (ρ s p) (π : k.Proof) : stray T (top (noted g) ρ s p π).2 =
    lastOut T (implied (mark (nar g s)) join k.h p.1 (head (M := Id) g ρ p π.1) π.2).2 := by
  rw [stray, lastOut, top_snd, List.filterMap_append, List.filterMap_eq_nil_iff.2, List.nil_append, List.filterMap_map, ← List.filterMap_eq_filter]
  · congr 2; funext z; by_cases h : z ∈ T <;> simp [h, Option.guard]
  · intro u hu; obtain ⟨w, rfl⟩ := head_wide g ρ p π.1 u hu; rfl
theorem h_le (k : Kind) : k.h ≤ 31 := by cases k <;> assumption
/-- A second input for a point of the registrar, among the points that check a proof. -/
def Second (ρ : Str k.own) (v : k.Heads) (s : Salt) (f : Fork k) (u : Addr × Node) : Prop :=
  (∃ π ∈ [f.2.1, f.2.2], .narrow s u.1 u.2 ∈ (top (noted g) ρ s f.1 π).2) ∧
    ∃ x', (u.1, x') ∈ points (nar g s) join k.h v ∧ u.2 ≠ x' ∧ nar g s u.1 u.2 = nar g s u.1 x'
theorem fork_spec {ρ v s} {f : Fork k} (h : forked (M := Id) g (audit (M := Id) g ρ v s) f) {T}
    (hT : ∀ u, u ∈ T ↔ u ∈ points (nar g s) join k.h v) : (f.2.1.2.length = k.h ∧ f.2.2.2.length = k.h) ∧
    ((∃ w, lastDiff (head (noted g) ρ f.1 f.2.1.1).2 (head (noted g) ρ f.1 f.2.2.1).2 = some w ∧ Collides g w) ∨
    ∃ u, (stray T (top (noted g) ρ s f.1 f.2.1).2).or (stray T (top (noted g) ρ s f.1 f.2.2).2) = some u ∧ Second g ρ v s f u) := by
  obtain ⟨a, b, n⟩ : opens (M := Id) g _ _ _ = true ∧ opens (M := Id) g _ _ _ = true ∧ _ := h
  rw [opens_iff] at a b
  refine ⟨⟨a.1, b.1⟩, ?_⟩
  simp only [stray_top, lastOut_congr hT]
  have m (π : k.Proof) {u} (hu : u ∈ (implied (mark (nar g s)) join k.h f.1.1 (head (M := Id) g ρ f.1 π.1) π.2).2) :
      Pt.narrow s u.1 u.2 ∈ (top (noted g) ρ s f.1 π).2 := by
    rw [top_snd]; exact List.mem_append_right _ (List.mem_map_of_mem hu)
  rcases stray_spec (nar g s) join k.h v (h_le k) f.1.1 (x := head (M := Id) g ρ f.1 f.2.1.1) a.1 a.2 with ⟨c, d, d'⟩ | ⟨u, x', c, d, d'⟩
  · rcases stray_spec (nar g s) join k.h v (h_le k) f.1.1 (x := head (M := Id) g ρ f.1 f.2.2.1) b.1 b.2 with ⟨c', e, e'⟩ | ⟨u, x', c', e, e'⟩
    · obtain ⟨w, hw, hc, -⟩ := (meet_head g ρ f.1 f.2.1.1 f.2.2.1).collides (by rw [head_fst, head_fst]; exact d.trans e.symm)
        fun t => n (Prod.ext t (d'.trans e'.symm))
      exact .inl ⟨w, hw, hc⟩
    · exact .inr ⟨u, by rw [c, c']; rfl, ⟨_, by simp, m _ e⟩, x', e'⟩
  · exact .inr ⟨u, by rw [c]; rfl, ⟨_, by simp, m _ d⟩, x', d'⟩

theorem correct_draw (e : Pt k Salt Msg ↪ X) (draw) {E} (hE : Tabled E All) : let S := scheme e draw
    (∀ x a, S.gapAt E x a = 0) ∧
    ∀ U due A, (S.system U).chance E (Scheme.gaps U due) A = 0 ∧ (S.system U).chance E (Scheme.errs U) A = 0 :=
  correct_of _ hE fun g κ hk x a => by
    have H := sim_oracle e g
    have hv (seed ρ) : fixed g _ = _ := sim_each (Sim.fixed g) fun c : Fin (2 ^ k.h) =>
      (Sim.fixed g).bind (sim_secret _ H seed (c, k.first)) (sim_head _ H ρ (c, k.first))
    simp only [fixed_bind, fixed_sample, show ∀ x, fixed g (oracle e x) = _ from H, hv, PMF.pure_bind, fixed_pure,
      show ∀ a b c, fixed g _ = _ from sim_audit _ H, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
    obtain ⟨seed, -, _, ⟨s, -, rfl⟩, rfl⟩ := hk
    simp only [Scheme.fails, fixed_bind, fixed_map, show ∀ a b, fixed g _ = _ from sim_secret _ H, output,
      show ∀ x, fixed g (oracle e x) = _ from H, show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join k.h,
      show ∀ a b c, fixed g _ = _ from sim_opens _ H, PMF.pure_map, PMF.pure_bind, Option.elim, fixed_pure]
    refine ⟨by simp, fun b => ?_⟩
    rw [if_pos ((opens_iff ..).2 ⟨path_length .., ?_⟩)]
    · simp [fixed_map, show ∀ x, fixed g (oracle e x) = _ from H, PMF.pure_map]
    · refine Eq.trans ?_ (implied_path _ join k.h _ x.1.1)
      congr 1
      rw [each_pure']; exact head_secret ..
theorem correct : Correct := fun _ _ _ _ hE => ⟨fun e => correct_draw e _ hE, fun e => correct_draw e _ hE⟩
theorem deadlineOpens : DeadlineOpens :=
  ⟨fun _ _ Th j h v c => (accepts_iff ..).2 ⟨path_length .., implied_path Th j h v c⟩,
    fun _ _ _ π h => by have := ((accepts_iff ..).1 h).1; rw [wire_length, this]⟩
theorem sizes : Sizes := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
  exact ⟨by simp [Kind.L, Kind.h], rfl, by decide, fun _ g pk p π h => by rw [wire_length, ((opens_iff ..).1 h).1]; rfl⟩
end Vrf.Hash.Audit
