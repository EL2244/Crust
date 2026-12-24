import StatelessSigner.LeafStep
/-! The cover step of the forgery reduction. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
theorem pr_mono' {Ω : Type} {i j : Fintype Ω} {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    @pr Ω i E ≤ @pr Ω j F := by cases Subsingleton.elim i j; exact pr_mono h
section sim
variable {Q A L R α : Type} (adv : List (Q × A) → Q) (need : Q → Option L) (a1 : Q → R → A) (a0 : Q → A)
  (fin : List (Q × A) → α)
/-- Run a strategy; a new query that needs the oracle asks it once; repeats are read off the history. -/
noncomputable def sim : ℕ → List (Q × A) → Prog L R α
  | 0, θ => .ret (fin θ)
  | n + 1, θ => if h : asked θ (adv θ) then sim n ((adv θ, h.choose) :: θ) else
      match need (adv θ) with
      | some l => .ask l fun r => sim n ((adv θ, a1 (adv θ) r) :: θ)
      | none => sim n ((adv θ, a0 (adv θ)) :: θ)
theorem run_mem (f : Q → A) (n : ℕ) (q a) (h : (q, a) ∈ run adv (fun _ => f) n) : a = f q := by
  induction n with
  | zero => simp [run] at h
  | succ n ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h; rfl
    · exact ih h
theorem asked_mono (f : Q → A) (k n : ℕ) (q) (h : asked (run adv (fun _ => f) k) q) :
    asked (run adv (fun _ => f) (k + n)) q := by
  induction n with
  | zero => exact h
  | succ n ih => exact asked_cons.2 (Or.inr ih)
theorem sim_spec {β : Type} (g : L → β) (o : L → R) (f : Q → A)
    (hf : ∀ q, f q = (need q).elim (a0 q) fun l => a1 q (o l))
    (hg : ∀ q q' l l', need q = some l → need q' = some l' → g l = g l' → q = q') (n k : ℕ) :
    (sim adv need a1 a0 fin n (run adv (fun _ => f) k)).eval o = fin (run adv (fun _ => f) (k + n)) ∧
    (∀ l, l ∈ (sim adv need a1 a0 fin n (run adv (fun _ => f) k)).qs o ↔ ∃ q, need q = some l ∧
      asked (run adv (fun _ => f) (k + n)) q ∧ ¬ asked (run adv (fun _ => f) k) q) ∧
    (((sim adv need a1 a0 fin n (run adv (fun _ => f) k)).qs o).map g).Nodup := by
  induction n generalizing k with
  | zero => simp [sim, Prog.eval, Prog.qs]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih (k + 1)
    have hm := asked_mono adv f (k + 1) n (adv (run adv (fun _ => f) k)) (asked_cons.2 (Or.inl rfl))
    rw [show k + (n + 1) = k + 1 + n by omega]
    generalize run adv (fun _ => f) (k + 1 + n) = θ' at *
    have hr := run_mem adv f k
    simp only [run] at a b c
    generalize run adv (fun _ => f) k = θ at *
    simp only [asked_cons] at b
    rw [sim]
    by_cases h : asked θ (adv θ)
    · rw [dite_eq_left h, hr _ _ h.choose_spec]
      refine ⟨a, fun l => (b l).trans ?_, c⟩
      grind
    · rw [dite_eq_right h]
      have := hf (adv θ)
      cases hn : need (adv θ) with
      | none =>
        simp only [hn, Option.elim] at this ⊢
        rw [← this]
        refine ⟨a, fun l => (b l).trans ?_, c⟩
        grind
      | some l0 =>
        simp only [hn, Option.elim, Prog.eval, Prog.qs] at this ⊢
        rw [← this]
        refine ⟨a, fun l => ?_, ?_⟩
        · rw [List.mem_cons, b]; grind
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hh => ?_, c⟩
          obtain ⟨l, hl, e⟩ := List.mem_map.1 hh
          obtain ⟨q, q1, -, q3⟩ := (b l).1 hl
          exact q3 (Or.inl (hg _ _ _ _ q1 hn e))
end sim
namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C) (u : t.U)
variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype C] [Inhabited t.R]
/-- The keyed function of ITSR; the message is (vk, m). -/
def G (p : t.P) (r : t.R) (M : t.Out × t.M) : Set t.Sec := Z.A.sel (Z.H8 (p, r, M.1, M.2))
noncomputable def need (vk : t.Out) : Qry t → Option ((t.O × t.M) × t.Out × t.M)
  | .sign v o m => if v = u then some ((o, m), vk, m) else none
  | _ => none
noncomputable def a1 (κ : Mat t) : Qry t → t.R → Ans t
  | .sign _ _ m, r => Z.aSig κ r m
  | _, _ => .stop
noncomputable def redItsr (c : Co t C × t.K) (p : t.P) :
    Prog ((t.O × t.M) × t.Out × t.M) t.R (t.R × t.Out × t.M) :=
  let κ := Z.mat p (Z.B9 c.2) fun _ => default
  sim (Z.adv c.1.1) (need u (Z.vk κ)) (Z.a1 κ) (Z.ansU u c.1.2 κ)
    (fun θ => (Z.sr (Z.out c.1.1 θ).2.2, Z.vk κ, (Z.out c.1.1 θ).2.1)) Z.n []
theorem need_some {vk q l} : need u vk q = some l ↔ q = .sign u l.1.1 l.1.2 ∧ l.2 = (vk, l.1.2) := by
  obtain ⟨⟨o, m⟩, x, y⟩ := l
  cases q <;> simp [need]; grind
theorem redItsr_spec (c p) (R : t.O × t.M → t.R) :
    let κ := Z.mat p (Z.B9 c.2) R
    (Z.redItsr u c p).eval (fun q => R q.1) = (Z.sr (Z.fs u c.1 κ), Z.vk κ, Z.fm u c.1 κ) ∧
    (∀ l, l ∈ (Z.redItsr u c p).qs (fun q => R q.1) ↔
      asked (Z.hU u c.1 κ) (.sign u l.1.1 l.1.2) ∧ l.2 = (Z.vk κ, l.1.2)) ∧
    (((Z.redItsr u c p).qs fun q => R q.1).map Prod.fst).Nodup := by
  intro κ
  obtain ⟨a, b, d⟩ := sim_spec (Z.adv c.1.1) (need u (Z.vk κ)) (Z.a1 (Z.mat p (Z.B9 c.2) fun _ => default))
    (Z.ansU u c.1.2 (Z.mat p (Z.B9 c.2) fun _ => default))
    (fun θ => (Z.sr (Z.out c.1.1 θ).2.2, Z.vk κ, (Z.out c.1.1 θ).2.1)) Prod.fst (fun q => R q.1)
    (Z.ansU u c.1.2 κ) (by
      rintro (v | ⟨v, o, m⟩ | v)
      · rfl
      · by_cases h : v = u <;> simp only [ansU, need, h, if_true, if_false] <;> rfl
      · rfl) (by
      intro q q' l l' h h' e
      rw [((need_some u).1 h).1, ((need_some u).1 h').1, e]) Z.n 0
  rw [Nat.zero_add] at a b
  refine ⟨a, fun l => (b l).trans ?_, d⟩
  simp only [need_some, run, asked, hU]; grind
/-- At most Q signed pairs a key, whatever the answers. -/
def Budget (Q : ℕ) : Prop := ∀ c f u,
  Set.ncard {x : t.O × t.M | asked (run (Z.adv c) (fun _ => f) Z.n) (.sign u x.1 x.2)} ≤ Q
theorem redItsr_valid {Q} (h : Z.Budget Q) : itsrValid (Z.redItsr u) Q := by
  intro c p R
  obtain ⟨-, b, d⟩ := Z.redItsr_spec u c p R
  refine ⟨d, le_trans ?_ (h c.1.1 (Z.ansU u c.1.2 (Z.mat p (Z.B9 c.2) R)) u)⟩
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup d, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
  simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_map] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  exact ((b l).1 hl).1
/-- The cover step. -/
theorem cover_le : pr (fun ω : (t.P × Co t C × t.K) × (t.O × t.M → t.R) =>
    Z.Cover u ω.1.2.1 (Z.mat ω.1.1 (Z.B9 ω.1.2.2) ω.2)) ≤ itsr Z.G (Z.redItsr u) := by
  unfold itsr; refine pr_mono' fun ω h => ?_
  obtain ⟨a, b, -⟩ := Z.redItsr_spec u ω.1.2 ω.1.1 ω.2
  simp only [a, b]
  refine ⟨fun q ⟨q1, q2⟩ e => ?_, fun s hs => ?_⟩
  · rw [q2] at e; simp only [Prod.mk.injEq] at e
    exact h.1 q.1.1 (e.2.2 ▸ q1)
  · obtain ⟨o, m, h1, h2⟩ := h.2 s hs
    exact ⟨((o, m), _, m), ⟨h1, rfl⟩, h2⟩
end Setup
end HashSigs.MarkingChances
