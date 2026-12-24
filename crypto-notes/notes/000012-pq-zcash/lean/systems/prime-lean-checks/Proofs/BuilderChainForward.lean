import Proofs.SharedCompleteness
import Proofs.BuilderInvariant
import HostPrograms.BuilderHost
/-! The anchor chain, forwards: from the entry of each epoch through its stamps to its tip. -/
set_option linter.deprecated false
namespace PrimeDesign.BuilderHist
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk}
/-- The stamps M, each marked with the anchor before it, lead from a to a'. -/
def Lk (E : Env) (C : Ev → Prop) (e : Nat) : W → List (W × Stp) → W → Prop
  | a, [], a' => a = a'
  | a, m :: M, a' => m.1 = a ∧ ∃ b, Hs E C .st [a, num e, m.2.1] b ∧ Lk E C e b M a'
theorem lk_append {e} : ∀ {M N a a'}, Lk E C e a (M ++ N) a' ↔ ∃ b, Lk E C e a M b ∧ Lk E C e b N a'
  | [], N, a, a' => by simp [Lk]
  | m :: M, N, a, a' => by
    simp only [List.cons_append, Lk, lk_append (M := M)]
    exact ⟨fun ⟨h1, b, h2, d, h3, h4⟩ => ⟨d, ⟨h1, b, h2, h3⟩, h4⟩, fun ⟨d, ⟨h1, b, h2, h3⟩, h4⟩ => ⟨h1, b, h2, d, h3, h4⟩⟩
theorem lk_fold {e} : ∀ {l : List Stp} {a a'}, Ok E C (l.foldlM (fun a x => h .st [a, num e, x.1]) a) a' → ∃ M, M.map (·.2) = l ∧ Lk E C e a M a'
  | [], a, a', h1 => ⟨[], rfl, ok_foldlM_nil.mp h1⟩
  | x :: l, a, a', h1 => by
    simp only [ok_foldlM_cons, ok_h] at h1
    obtain ⟨b, h1, h2⟩ := h1
    obtain ⟨M, rfl, h3⟩ := lk_fold h2
    exact ⟨(a, x) :: M, rfl, rfl, b, h1, h3⟩
theorem marks_ok {e} : ∀ {M a a'}, Lk E C e a M a' → Ok E C (marks e a (M.map (·.2))) M ∧ Cost E (marks e a (M.map (·.2))) M.length
  | [], _, _, _ => ⟨ok_pure.mpr rfl, Cost.pure⟩
  | m :: M, a, a', ⟨h1, b, h2, h3⟩ => by
    subst h1
    have ⟨h4, h5⟩ := marks_ok h3
    simp only [List.map_cons, marks]
    refine ⟨by simpa using ⟨b, h2, h4⟩, (Cost.h.bind fun w hw => Cost.bind (n := M.length) ?_ fun _ _ => .pure).le (by simp; omega)⟩
    cases hw.symm.trans (ok_h.mpr h2).1; exact h5
/-- a is on the way. -/
def On (a : W) (M : List (W × Stp)) (a' : W) : Prop := a ∈ M.map (·.1) ∨ a = a'
theorem lk_on {e a a'} : ∀ {M}, Lk E C e a M a' → On a M a'
  | [], h1 => .inr h1
  | _ :: _, h1 => .inl (by simp [h1.1])
theorem lk_drop {e a a'} : ∀ {M a0}, Lk E C e a0 M a' → On a M a' → Lk E C e a (M.dropWhile (·.1 ≠ a)) a'
  | [], _, _, h2 => by simpa [On, Lk] using h2
  | m :: M, a0, ⟨h1, b, h3, h4⟩, h2 => by
    by_cases k : m.1 = a
    · rw [List.dropWhile_cons_of_neg (by simp [k])]; exact ⟨k, b, k ▸ h1 ▸ h3, h4⟩
    · rw [List.dropWhile_cons_of_pos (by simp [k])]
      exact lk_drop h4 (h2.imp_left fun u => (List.mem_cons.mp u).resolve_left fun v => k v.symm)
theorem lk_mem {e a'} {m : W × Stp} : ∀ {M a0}, Lk E C e a0 M a' → m ∈ M → ∃ b, Hs E C .st [m.1, num e, m.2.1] b ∧ On b M a'
  | n :: M, a0, ⟨h1, b, h3, h4⟩, h2 => by
    rcases List.mem_cons.mp h2 with rfl | h2
    · exact ⟨b, h1 ▸ h3, (lk_on h4).imp_left (List.mem_cons_of_mem _)⟩
    · obtain ⟨d, h5, h6⟩ := lk_mem h4 h2; exact ⟨d, h5, h6.imp_left (List.mem_cons_of_mem _)⟩
/-- Epoch e of the state s. -/
def Era (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) (s : St) (e : Nat) (P : W → Prop) : Prop := ∃ a M, Hs E C .ep [prev s e, num e] a ∧
  M.map (·.2) = eps c B e ∧ Lk E C e a M (tip s e) ∧ ∀ x, P x → On x M (tip s e)
def Fwd (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) (s : St) : Prop := (∃ r, s.2 = (c.ep B.length, s.1) :: r) ∧
  (∀ y ∈ s.2, y.1 ≤ c.ep B.length) ∧ ∀ e, e ≤ c.ep B.length → Era c E C B s e fun x => (e, x) ∈ s.2
theorem run_fwd {s : (histBuilder c).St} (r : Run c (histBuilder c) E C B s) : Fwd c E C B s := by
  induction r with
  | nil h1 =>
    obtain ⟨a, h0, h2⟩ := (ok_bind (β := St)).mp h1
    cases ok_pure.mp h2
    have z : c.ep ([] : List Blk).length = 0 := by simp [Cfg.ep]
    rw [Fwd, z]
    refine ⟨⟨[], rfl⟩, by simp, fun e h4 => ?_⟩
    obtain rfl : e = 0 := by omega
    exact ⟨a, [], by simpa [prev] using h0, rfl, by simp [Lk, tip_cons], by simp [On, tip_cons]⟩
  | @snoc B s b s' _ _ _ h1 ih =>
    obtain ⟨z, r0⟩ := s
    obtain ⟨⟨r, hr⟩, hs, he⟩ := ih
    obtain ⟨a0, r'⟩ := s'
    replace h1 : Ok E C (tick c (z, r0) B.length b) ((a0, r') : St) := h1
    simp only [tick, ok_bind, ok_pure, ok_ite, ok_h] at h1 hr hs
    obtain ⟨a1, h1, _, h0, h9⟩ := h1
    cases h9
    obtain ⟨N, rfl, hN⟩ := lk_fold h1
    have e1 : c.ep (B.length + 1) ≤ c.ep B.length + 1 := ep_step (c := c) (B.length + 1)
    have e4 : c.ep B.length ≤ c.ep (B.length + 1) := ep_mono (Nat.le_succ _)
    have tz : tip (z, r0) (c.ep B.length) = z := by rw [hr, tip_cons, if_pos rfl]
    have t1 : tip (a0, (c.ep (B.length + 1), a0) :: (c.ep B.length, a1) :: r0) (c.ep B.length) = a1 := by
      rw [tip_cons, tip_cons, if_pos rfl]; split
      · rcases h0 with ⟨u, _⟩ | ⟨_, u⟩; omega; exact u.symm
      · rfl
    have t2 : ∀ e, e < c.ep B.length → tip (a0, (c.ep (B.length + 1), a0) :: (c.ep B.length, a1) :: r0) e = tip (z, r0) e := fun e k => by
      rw [tip_cons, tip_cons, if_neg (by omega), if_neg (by omega)]; rfl
    have p2 : ∀ e, e ≤ c.ep B.length → prev (a0, (c.ep (B.length + 1), a0) :: (c.ep B.length, a1) :: r0) e = prev (z, r0) e := fun e k' => by
      unfold prev; split; rfl; exact t2 _ (by omega)
    rw [Fwd, List.length_append, List.length_singleton]
    refine ⟨⟨_, rfl⟩, ?_, fun e h4 => ?_⟩
    · simp only [List.mem_cons]
      rintro y (rfl | rfl | hy)
      · exact Nat.le_refl _
      · exact e4
      · have := hs y hy; omega
    · rw [Era, eps_snoc]
      rcases Nat.lt_trichotomy e (c.ep B.length) with k | rfl | k
      · obtain ⟨a, M, j1, j2, j3, j4⟩ := he e (by omega)
        rw [p2 e (by omega), t2 e k, if_neg (by omega), List.append_nil]
        refine ⟨a, M, j1, j2, j3, fun x hx => j4 x ?_⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hx
        rcases hx with u | u | u; omega; omega; exact u
      · obtain ⟨a, M, j1, j2, j3, j4⟩ := he _ (Nat.le_refl _)
        rw [tz] at j3 j4
        rw [p2 _ (Nat.le_refl _), t1, if_pos rfl]
        refine ⟨a, M ++ N, j1, by simp [j2], lk_append.mpr ⟨z, j3, hN⟩, fun x hx => ?_⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hx
        rcases hx with u | u | u
        · rcases h0 with ⟨v, _⟩ | ⟨_, v⟩; omega; exact .inr (u.2.trans v.symm)
        · exact .inr u.2
        · rcases j4 x u with v | rfl
          · exact .inl (by rw [List.map_append]; exact List.mem_append_left _ v)
          · exact (lk_on hN).imp_left fun v => by rw [List.map_append]; exact List.mem_append_right _ v
      · obtain rfl : e = c.ep (B.length + 1) := by omega
        have := ep_mono (c := c) (Nat.sub_le B.length 1)
        rw [if_neg (by omega), eps_late (by omega), tip_cons, if_pos rfl, prev, if_neg (by omega), show c.ep (B.length + 1) - 1 = c.ep B.length by omega, t1]
        refine ⟨a0, [], (h0.resolve_right fun u => u.1 k).2, rfl, rfl, fun x hx => ?_⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hx
        rcases hx with u | u | u
        · exact .inr u.2
        · omega
        · have := hs _ u; simp only at this; omega
end PrimeDesign.BuilderHist
