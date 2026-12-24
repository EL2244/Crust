import Vrf.Vole.Proof.Hide.Compare
import Vrf.Vole.Proof.Hide.CountFake
/-! # Lists of jobs, and the invariant of the two games -/
noncomputable section
namespace Vrf.Vole.Setup
open Classical Common Gadget Shape Function
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ} {n : ℕ}
abbrev Lg (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) := Nizk.Log (Pt.Ans (R := R) (X := X))
variable {L L' : List (A.St × A.W)} {l : A.Sim}

theorem firsts_sub : ∀ {L : List (A.St × A.W)} {x}, x ∈ firsts L → x ∈ L
  | [], _, h => h
  | y :: L, x, h => by
    unfold firsts at h
    split at h
    · exact List.mem_cons_of_mem _ (firsts_sub h)
    · exact (List.mem_cons.1 h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (firsts_sub h)
theorem firsts_meet : ∀ {L : List (A.St × A.W)} {x}, x ∈ L → ∃ y ∈ firsts L, A.U.st y.1 = A.U.st x.1
  | y :: L, x, h => by
    unfold firsts
    split
    · next c =>
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨z, hz, e⟩ := c.2
        obtain ⟨v, hv, e'⟩ := firsts_meet hz
        exact ⟨v, hv, e'.trans e⟩
      · exact firsts_meet h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨v, hv, e⟩ := firsts_meet h
        exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
theorem mem_jobs : ∀ {L : List (A.St × A.W)} {l : A.Sim} {j}, j ∈ jobs L l →
    (j.s, j.w) ∈ L ∧ j.k < l.length ∧ ∃ y ∈ l, y.2 = some j.m
  | [], _, _, h => by simp [jobs] at h
  | _ :: _, [], _, h => by simp [jobs] at h
  | x :: L, y :: l, j, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
      exact ⟨List.mem_cons_self, by simp, y, List.mem_cons_self, hm⟩
    · obtain ⟨a, b, z, c, d⟩ := mem_jobs h
      exact ⟨List.mem_cons_of_mem _ a, by simp; omega, z, List.mem_cons_of_mem _ c, d⟩
theorem jobs_mem : ∀ {L : List (A.St × A.W)} {l : A.Sim}, L.map Prod.fst = l.map Prod.fst → ∀ {y m}, y ∈ l → y.2 = some m →
    ∃ j ∈ jobs L l, j.s = y.1 ∧ j.m = m
  | [], [], _, _, _, h, _ => by cases h
  | [], _ :: _, e, _, _, _, _ => by cases e
  | _ :: _, [], e, _, _, _, _ => by cases e
  | x :: L, z :: l, e, y, m, h, hm => by
    obtain ⟨e, e'⟩ := List.cons.inj e
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨⟨x.1, x.2, m, l.length⟩, List.mem_append_left _ (by simp [hm]), e, rfl⟩
    · obtain ⟨j, hj, a⟩ := jobs_mem e' h hm
      exact ⟨j, List.mem_append_right _ hj, a⟩
theorem set_ne {z} (h : A.Γ.set l z ≠ none) : ∃ y ∈ l, ∃ m, y.2 = some m ∧ ∃ i, z = .grind m.h i ∨ z = .delta m.h i := by
  obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
  exact ⟨y, hy, m, hm, install_ne (by rw [e]; simp)⟩
theorem set_cons (s) (m : Option (A.O.Made A.F)) (z) :
    A.Γ.set ((s, m) :: l) z = (m.bind fun m => A.F.install m.plan m.h z).or (A.Γ.set l z) := by
  show List.findSome? _ _ = Option.or _ (List.findSome? _ _)
  rw [List.findSome?_cons]; split <;> simp [*]
theorem hid_not_ground {j : A.Job} {u z} (h : j.hid u z) : ¬ z.ground := by
  rcases h with ⟨-, rfl⟩ | (e | ⟨_, rfl⟩) | ⟨_, _, rfl⟩
  · exact id
  · obtain ⟨_, _, rfl, -⟩ := A.Y.nodes_at _ _ _ _ _ _ e; exact id
  · exact id
  · exact id
theorem ground_ground {j : A.Job} {z} (h : j.ground z) : z.ground := by obtain ⟨_, rfl | rfl⟩ := h <;> trivial
theorem at_update (ω : A.Ω n) {k} (hk : k < n) (γ) : Ω.at (update ω ⟨k, hk⟩ γ) k = γ := by simp [Ω.at, hk]
theorem at_update_lt (ω : A.Ω n) {k} (hk : k < n) (γ) {i} (h : i < k) : Ω.at (update ω ⟨k, hk⟩ γ) i = ω.at i := by
  unfold Ω.at; split
  · exact update_of_ne (fun e => by cases e; omega) ..
  · rfl
theorem bad_grows {log log' : Lg R X} {ω : A.Ω n} (e : log ⊆ log') (h : bad L l log ω) : bad L l log' ω :=
  h.imp_right (Or.imp_left fun ⟨j, hj, z, hz, a⟩ => ⟨j, hj, z, e hz, a⟩)
theorem bad_cons {log log' : Lg R X} {ω ω' : A.Ω n} {x y} (f : firsts L' = x :: firsts L) (e : log ⊆ log')
    (a : ∀ k < l.length, ω'.at k = ω.at k) (h : bad L l log ω) : bad L' (y :: l) log' ω' := by
  unfold bad; rw [f]
  refine h.imp (fun ⟨z, hz, b⟩ => ⟨z, List.mem_cons_of_mem _ hz, b⟩) (Or.imp (fun ⟨j, hj, z, hz, b⟩ =>
    ⟨j, List.mem_append_right _ hj, z, e hz, by rwa [a _ (mem_jobs hj).2.1]⟩) fun h p => h ?_)
  exact ((List.pairwise_append.1 p).2.1).imp_of_mem fun {j j'} hj hj' b => by
    rwa [a _ (mem_jobs hj).2.1, a _ (mem_jobs hj').2.1] at b

structure Inv (n k : ℕ) (L : List (A.St × A.W)) (l : A.Sim) (log : Lg R X) (T : Tb R X) (O : A.Ω n → Tb R X) : Prop where
  cover : ∀ z, T z ≠ none → Logged log z
  room : l.length + k ≤ n
  align : (firsts L).map Prod.fst = l.map Prod.fst
  ground : ∀ ω z, z.ground → O ω z = A.Γ.set l z
  hid : ∀ ω z, ¬ z.ground → O ω z ≠ none → ∃ j ∈ jobs (firsts L) l, j.hid (ω.at j.k).1 z
  near : ∀ ω ω', (∀ k < l.length, ω'.at k = ω.at k) → O ω' = O ω
  again : A.co.once → ∀ j ∈ jobs (firsts L) l, ∀ ω, ¬ bad L l log ω → ∀ g, Extends g T → Extends g (O ω) →
    val g (ζ.prove A.O (said j.s) (A.x j.s j.w)) = some j.m.π
variable {k : ℕ} {log : Lg R X} {T : Tb R X} {O : A.Ω n → Tb R X} (I : Inv n k L l log T O) {ω : A.Ω n}
include I
theorem Inv.owner {z} (h : O ω z ≠ none) : ∃ j ∈ jobs (firsts L) l, j.ground z ∨ j.hid (ω.at j.k).1 z := by
  by_cases g : z.ground
  · rw [I.ground ω z g] at h
    obtain ⟨y, hy, m, hm, e⟩ := set_ne h
    obtain ⟨j, hj, -, rfl⟩ := jobs_mem I.align hy hm
    exact ⟨j, hj, .inl e⟩
  · obtain ⟨j, hj, e⟩ := I.hid ω z g h
    exact ⟨j, hj, .inr e⟩
theorem Inv.free {log' : Lg R X} (h : ¬ bad L l log' ω) {z} (hz : Logged log' z) : O ω z = none := by_contra fun c => by
  obtain ⟨j, hj, e⟩ := I.owner c
  obtain ⟨y, hy, rfl⟩ := hz
  exact h (.inr (.inl ⟨j, hj, y, hy, e⟩))
theorem Inv.keep {z} (r) (hr : r ∈ (ro Pt.law z T).support) : Inv n k L l (⟨z, r.1⟩ :: log) r.2 O :=
  { I with
    cover := record_covers Pt.law (call z) I.cover ((r.1, ⟨z, r.1⟩ :: log), r.2)
      ((PMF.mem_support_bind_iff ..).2 ⟨r, hr, by simp [Nizk.record, Prog.serve, lawWith]⟩)
    again := fun o j hj ω b g e => I.again o j hj ω (fun c => b (bad_grows (List.subset_cons_self ..) c)) g (ro_keeps _ hr e).1 }
/-- Off the bad event, a new job meets neither the log nor the older entries. -/
theorem Inv.apart {s w m log'} {ω' : A.Ω n} (f : firsts L' = (s, w) :: firsts L) (a : ∀ k < l.length, ω'.at k = ω.at k)
    (h : ¬ bad L' ((s, some m) :: l) log' ω') : (∀ z, Logged log' z → O ω z = none) ∧
      ∀ z, (Job.mk s w m l.length).hid (ω'.at l.length).1 z ∨ (Job.mk s w m l.length).ground z → ¬ Logged log' z ∧ O ω z = none := by
  refine ⟨fun z => I.free fun c => h (bad_cons f (List.Subset.refl _) a c), fun z hz => ⟨?_, by_contra fun c => ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact h (.inr (.inl ⟨_, by rw [f]; exact List.mem_cons_self, y, hy, hz.symm⟩))
  · obtain ⟨j, hj, e⟩ := I.owner c
    refine h (.inr (.inr fun p => ?_))
    rw [f] at p
    obtain ⟨p, q⟩ := (List.pairwise_cons.1 p).1 j hj
    rcases hz with hz | hz <;> rcases e with e | e
    · exact hid_not_ground hz (ground_ground e)
    · exact q z ⟨hz, by rwa [a _ (mem_jobs hj).2.1]⟩
    · obtain ⟨_, rfl | rfl⟩ := hz <;> obtain ⟨_, e | e⟩ := e <;> first | (injection e with e _; exact p e) | cases e
    · exact hid_not_ground e (ground_ground hz)
end Vrf.Vole.Setup
