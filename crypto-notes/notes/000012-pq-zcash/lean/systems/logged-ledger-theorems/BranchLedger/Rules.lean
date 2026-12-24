import BranchLedger.PrunedForms
/-! The rules give lag, p and a schedule. A seam u is a height after which timing or depth moves: t0 = u + 1. -/
namespace BranchLedgers
structure Rules where
  /-- the branch in force at a height; cuts as they came to be, and as branch b knows them (own b) -/
  (br cut era γ Λ dT : ℕ → ℕ)
  own : ℕ → ℕ → ℕ
  era_cut : ∀ f t, f ≤ era t ↔ cut f ≤ t
  own_mono : ∀ b, Monotone (own b)
  own_eq : ∀ t, ∀ u ≤ t, own (br t) u = era u
  life : ∀ b, 0 < Λ b
  gap : ∀ f, cut f + γ (br (cut (f + 1))) + Λ (br (cut (f + 1))) ≤ cut (f + 1)
  /-- the tree grows only, and before it is full -/
  deep : ∀ t, dT (br t) ≤ dT (br (t + 1)) ∧ (dT (br t) < dT (br (t + 1)) → t + 1 ≤ 2 ^ dT (br t))
namespace Rules
variable (R : Rules)
def tm (t : ℕ) : ℕ × ℕ × ℕ := (R.γ (R.br t), R.Λ (R.br t), R.dT (R.br t))
abbrev Seam (u : ℕ) : Prop := R.tm u ≠ R.tm (u + 1)
/-- Old forms die; the tree holds the height; past a seam: index at least f0, and l ≥ t0 or, at equal depth, alive at t0. -/
def cites (b l t : ℕ) : Bool := decide ((b = R.br t ∧ t < 2 ^ R.dT b) ∧ ∀ u < t, R.Seam u → R.era u ≤ R.era (l - R.γ b) ∧
  (u + 1 ≤ l ∨ R.dT (R.br u) = R.dT (R.br (u + 1)) ∧ u + 1 < l + R.Λ (R.br u)))
def pb (b l : ℕ) : Bool := decide (R.own b (l - R.γ b) < R.own b (l + R.Λ b - 1))
/-- Kept by the rule in force, and what was held at t0 up to t0 + δ. -/
abbrev KeepS (δ h g : ℕ) : Prop := h + 1 < R.cut (g + 1) + R.γ (R.br h) + R.Λ (R.br h) + δ ∨ ∃ u < h, R.Seam u ∧ g ≤ R.era u ∧ h < u + 1 + δ
abbrev KeepR (δ h l : ℕ) : Prop := h < l + R.Λ (R.br h) + δ ∨ ∃ u < h, R.Seam u ∧ l ≤ u + 1 ∧ h < u + 1 + δ
theorem mono : Monotone R.era := fun _ _ h => (R.era_cut _ _).2 (((R.era_cut _ _).1 le_rfl).trans h)
theorem lt_cut {g t} (h : R.era t ≤ g) : t < R.cut (g + 1) := not_le.mp fun c => by have := (R.era_cut _ _).2 c; omega
/-- No seam between s and t, or a first and a last one. -/
theorem seams {s t} (h : s ≤ t) : R.tm s = R.tm t ∨ (∃ u, s ≤ u ∧ u < t ∧ R.Seam u ∧ R.tm s = R.tm u) ∧
    ∃ u, s ≤ u ∧ u < t ∧ R.Seam u ∧ R.tm (u + 1) = R.tm t := by
  induction t, h using Nat.le_induction with
  | base => exact .inl rfl
  | succ t h ih =>
    by_cases c : R.Seam t
    · exact .inr ⟨ih.elim (fun e => ⟨t, h, t.lt_succ_self, c, e⟩) fun x => x.1.imp fun u y => ⟨y.1, by omega, y.2.2⟩, t, h, t.lt_succ_self, c, rfl⟩
    · rw [← not_not.mp c]
      exact ih.imp_right fun x => ⟨x.1.imp fun u y => ⟨y.1, by omega, y.2.2⟩, x.2.imp fun u y => ⟨y.1, by omega, y.2.2⟩⟩
theorem lag (b l t) (c0 : R.cites b l t) (till : t < l + R.Λ b) : R.era t ≤ R.era (l - R.γ b) + 1 := by
  obtain ⟨⟨rfl, -⟩, c⟩ := of_decide_eq_true c0
  refine not_lt.mp fun n => ?_
  have a := R.lt_cut (le_refl (R.era (l - R.γ (R.br t))))
  have g := R.gap (R.era (l - R.γ (R.br t)) + 1)
  have le := (R.era_cut _ _).1 (Nat.succ_le_of_lt n)
  rcases R.seams le with e | ⟨-, u, x, y, s, -⟩
  · simp only [tm, Prod.mk.injEq, Nat.succ_eq_add_one] at e le; omega
  · have := (c u y s).1; have := (R.era_cut _ _).2 x; omega
theorem win (b l t) (c : R.cites b l t) (_ : l ≤ t) (till : t < l + R.Λ b) (h : R.era (l - R.γ b) < R.era t) : R.pb b l := by
  obtain ⟨⟨rfl, -⟩, -⟩ := of_decide_eq_true c
  rw [← R.own_eq t _ (by omega), ← R.own_eq t _ le_rfl] at h
  exact decide_eq_true (h.trans_le (R.own_mono _ (by omega)))
variable {W : Type} {P : Par W}
/-- The chain runs on these rules. -/
def Runs (P : Par W) : Prop := P.era = R.era ∧ P.γ = R.γ ∧ P.Λ = R.Λ ∧ P.dT = R.dT ∧ ∀ b l t, P.cites b l t → R.cites b l t
/-- **What is held.** Any validator that keeps at least this (the later of both rules, say) lacks nothing. -/
def sched (r : R.Runs P) (δ : ℕ) (kS kR : ℕ → ℕ → Bool) (hS : ∀ h g, R.KeepS δ h g → kS h g) (hR : ∀ h l, R.KeepR δ h l → kR h l) : P.Sched where
  δ := δ
  dep t := R.dT (R.br t)
  keepS := kS
  keepR := kR
  era0 := r.1 ▸ Nat.eq_zero_of_not_pos fun n => by have := (R.era_cut 1 0).1 n; have := R.gap 0; have := R.life (R.br (R.cut (0 + 1))); simp at *; omega
  step t := r.1 ▸ not_lt.mp fun n => by
    have := (R.era_cut (R.era t + 1 + 1) _).1 n; have := R.lt_cut (le_refl (R.era t)); have := R.gap (R.era t + 1)
    have := R.life (R.br (R.cut (R.era t + 1 + 1))); omega
  grow := R.deep
  now t h le := hS _ _ (.inl (by have := R.lt_cut (le_refl (R.era t)); have := R.life (R.br h); rw [r.1]; omega))
  need b l t c0 since till := by
    obtain ⟨⟨rfl, -⟩, c⟩ := of_decide_eq_true (r.2.2.2.2 _ _ _ c0)
    simp only [Par.ix, r.1, r.2.1, r.2.2.1, r.2.2.2.1] at till ⊢
    refine ⟨?_, fun h le => ?_⟩
    · have : ∀ s, l ≤ s → s ≤ t → R.dT (R.br s) = R.dT (R.br l) := fun s a => by
        induction s, a using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ s a ih =>
          refine fun x => Eq.trans ?_ (ih (by omega))
          by_cases z : R.Seam s
          exacts [((c s x z).2.resolve_left (by omega)).1.symm, congrArg (·.2.2) (not_not.mp z).symm]
      exact this t since le_rfl
    have lf := R.life (R.br h)
    rcases le_total t h with o | o <;> rcases R.seams o with e | ⟨⟨u, x, y, s, e⟩, -⟩ <;> simp only [tm, Prod.mk.injEq] at e
    · exact ⟨hR _ _ (.inl (by omega)), fun g a _ => hS _ _ (.inl (by have := R.lt_cut a; omega))⟩
    · exact ⟨hR _ _ (.inr ⟨u, y, s, by omega, by omega⟩), fun g _ a => hS _ _ (.inr ⟨u, y, s, a.trans (R.mono x), by omega⟩)⟩
    · exact ⟨hR _ _ (.inl (by omega)), fun g a _ => hS _ _ (.inl (by have := R.lt_cut a; omega))⟩
    · refine ⟨hR _ _ (.inl ((c u y s).2.elim (by omega) (by omega))), fun g a _ => hS _ _ (.inl ?_)⟩
      have := R.lt_cut ((R.mono x).trans ((c u y s).1.trans a))
      omega
/-- The least such validator; it runs. -/
def least (r : R.Runs P) (δ : ℕ) : P.Sched := R.sched r δ (fun h g => decide (R.KeepS δ h g))
  (fun h l => decide (R.KeepR δ h l)) (fun _ _ => decide_eq_true) fun _ _ => decide_eq_true
/-- **Pruning.** On any moves it gives the verdicts of the validator that keeps all. -/
theorem pruned (r : R.Runs P) (δ kS kR hS hR) (ops : List P.Op) : let σ := R.sched r δ kS kR hS hR
    Par.verdicts (Par.St.step σ) (P.st0 σ) ops = Par.verdicts (Par.fullStep δ) (0, 0, [], []) ops :=
  Par.same_verdicts _ ops _ _ _ (Par.rep0 _)
/-- A stricter rule implies B4(b): at the last seam u both indices, and l ≥ t0 or, no depth having moved since l, alive under all earlier rules. -/
theorem stricter_rule {l t u} (f : t < 2 ^ R.dT (R.br t)) (last : ∀ v < t, R.Seam v → v ≤ u) (e : R.tm (u + 1) = R.tm t)
    (i : R.era u ≤ R.era (l - R.γ (R.br u)) ∧ R.era u ≤ R.era (l - R.γ (R.br (u + 1))))
    (h : u + 1 ≤ l ∨ ∀ v ≤ u, (l ≤ v → R.dT (R.br v) = R.dT (R.br (v + 1))) ∧ u + 1 < l + R.Λ (R.br v)) : R.cites (R.br t) l t :=
  decide_eq_true ⟨⟨rfl, f⟩, fun v x s => have := last v x s
    ⟨(R.mono this).trans ((Prod.mk.inj e).1 ▸ i.2), h.elim (by omega) fun h => by have := h v this; omega⟩⟩
/-- The pause is at most the lag γ of the branch in force: then the newest anchor can be cited. -/
theorem pause {t} (f : t < 2 ^ R.dT (R.br t)) (h : ∀ u < t, R.Seam u → u + R.γ (R.br t) ≤ t) : R.cites (R.br t) t t :=
  decide_eq_true ⟨⟨rfl, f⟩, fun u l s => have := h u l s; ⟨R.mono (by omega), .inl l⟩⟩
/-- The initial timing, then from t0 any lag, life and greater depth. -/
def two (t0 g L d : ℕ) (h : 0 < L ∧ g + L ≤ 2 ^ 15 ∧ 25 ≤ d ∧ t0 ≤ 2 ^ 25) : Rules where
  br t := if t < t0 then 0 else 1
  cut f := f * 2 ^ 15
  era t := t / 2 ^ 15
  γ b := if b = 0 then 512 else g
  Λ b := if b = 0 then 4096 else L
  dT b := if b = 0 then 25 else d
  own _ t := t / 2 ^ 15
  era_cut _ _ := by omega
  own_mono _ _ _ := Nat.div_le_div_right
  own_eq _ _ _ := rfl
  life _ := by split_ifs <;> omega
  gap _ := by split_ifs <;> omega
  deep _ := by split_ifs <;> omega
end Rules
end BranchLedgers
