import StaticForgery
import Games.N000012.Tabled
/-! Note 000012 (walk signatures and ladder hypertrees): the forgery games for `U` keys against EUF-CMA. Since a message is a pair of
a key's number and a message of the note, EUF-CMA of the scheme below is the game for `U` keys; for `U = 1` it is the game for one
key. -/
open Sylvanite ENNReal SiblingCounting Classical
open Walk (pr)
set_option linter.unusedSectionVars false
namespace Games.N000012

theorem pr_mono {Ω : Type} [Fintype Ω] {p q : Ω → Prop} (h : ∀ x, p x → q x) : pr p ≤ pr q :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (cnt_mono h)) (Nat.cast_nonneg _)

namespace Walks
open Walk
variable {α X X' Lab Pid Rnd Msg : Type} {N C U : ℕ} (S : Walk.Scheme α X X' Lab Pid Rnd Msg N C)
  [Fintype α] [DecidableEq α] [Fintype X] [Fintype Pid] [Fintype Rnd] [Fintype Msg] [DecidableEq Msg] [Nonempty Pid] [Nonempty Rnd] [Nonempty X]

/-- The public keys, read off the identifiers and labels. -/
def keys (pid : Fin U → Pid) (label : Fin U → Addr α N → Lab) (u : Fin U) : Lab × Pid := (label u (0, fun _ => none), pid u)

/-- Walk signatures for `U` keys. -/
noncomputable def scheme (U : ℕ) := tabled (T := Scheme.Tables α X Pid Rnd Msg N U) (fun t => S.ak t.1 t.2.2)
  (fun t p => S.sign t.1 t.2.2 p (t.2.1 p)) fun pk p σ => S.Vf (pk p.1) p.2 σ

/-- The same with all labels in the public key. -/
noncomputable def shown (U : ℕ) := tabled (T := Scheme.Tables α X Pid Rnd Msg N U) (fun t => (t.1, S.label t.1 t.2.2))
  (fun t p => S.sign t.1 t.2.2 p (t.2.1 p)) fun pk p σ => S.Vf (keys pk.1 pk.2 p.1) p.2 σ

/-- Signatures verify. -/
theorem verifies (t p σ) (h : (scheme S U).sign (S.ak t.1 t.2.2) t p = .pure (some σ)) :
    (scheme S U).verify (S.ak t.1 t.2.2) p (some σ) = .pure true :=
  congrArg Comp.pure (decide_eq_true ⟨σ, rfl, S.sign_verifies _ _ _ _ _ (Comp.pure.inj h)⟩)

/-- The note's game is EUF-CMA with all labels in the public key, for forgers that ask at most `q` signatures. -/
theorem forge_eq (q) (B : Scheme.Forger α X' Lab Pid Rnd Msg N C U) (hB : ∀ pid l, (program (B pid l)).Cost signs q) :
    chance ((shown S U).euf fun pk => program (B pk.1 pk.2)) =
      ENNReal.ofReal (pr fun s : Scheme.Tables α X Pid Rnd Msg N U => S.Forge s.1 s.2.1 s.2.2 q B) := by
  rw [shown, euf_program]
  congr; funext s
  exact propext ⟨fun h => ⟨within (run_length _ _ _ (hB ..)), h⟩, (·.2)⟩

/-- Theorem 5 for every standard forger `A` with `q` signing queries; the reductions run `A` with its coins fixed. -/
theorem bound [NeZero U] (hh : S.h ≤ N) (D : Fin N → α) (s₀) (q) (A) (hA : ∀ pk, (A pk).Cost signs q) :
    ∃ d : _ → _, Fixes A d ∧ let B : Scheme.Forger α X' Lab Pid Rnd Msg N C U := fun pid l => strategy s₀ (d (keys pid l))
      chance ((scheme S U).euf A) ≤ ENNReal.ofReal (
        pr (fun s : Scheme.Tables α X Pid Rnd Msg N U => S.Cover s.1 s.2.1 s.2.2 q (S.toCover B))
        + 2 * pr (fun s : Scheme.Tables α X Pid Rnd Msg N U => S.Found s.1 s.2.1 s.2.2 (S.toFinder B D))
        + (U : ℝ) ^ 2 / (2 * (Fintype.card Pid * Fintype.card X))) := by
  obtain ⟨d, hd, le⟩ := euf_le (T := Scheme.Tables α X Pid Rnd Msg N U) _ _ _ s₀ A
  refine ⟨d, hd, le.trans ((euf_program ..).trans_le (ofReal_le_ofReal (le_trans (pr_mono fun s h => ?_) (S.forge_le q _ hh D))))⟩
  exact ⟨within (run_length _ _ _ (cost_strategy s₀ (hd.1 _) (hA _))), h⟩
end Walks

namespace Ladders
open CodedHypertree
variable {n : ℕ} {K L X O Rnd Msg : Type} [Field K] {C U : ℕ} [NeZero C] (S : CodedHypertree.Scheme n K L X O Rnd Msg C U)
  [Fintype X] [Fintype Rnd] [Fintype Msg] [DecidableEq Msg] [Nonempty Rnd] [Nonempty X]

/-- Ladder hypertrees for `U` keys. -/
noncomputable def scheme := tabled (T := S.Tables) (fun t => S.ak t.2) (fun t p => S.sign t.2 p (t.1 p)) fun pk p σ => S.Vf p.1 (pk p.1) p.2 σ

/-- Signatures verify, if the digest avoids the unused slots. -/
theorem verifies (hP : Shape S.P) (hG : ∀ u k R c m D, S.G u k R c m = some D → S.Masked D.1) (t p σ)
    (h : (scheme S).sign (S.ak t.2) t p = .pure (some σ)) : (scheme S).verify (S.ak t.2) p (some σ) = .pure true :=
  congrArg Comp.pure (decide_eq_true ⟨σ, rfl, S.sign_verifies _ hP hG _ _ _ (Comp.pure.inj h)⟩)

/-- A strategy that asks for signatures releases each of them. -/
def releases : Strat (Fin U × Msg) (Option (Sig K L X Rnd C)) ((Fin U × Msg) × Sig K L X Rnd C) → Scheme.Play n K L X Rnd Msg C U
  | .done o => .done o
  | .ask p k => .ask (true, p) fun a => releases (k a.2)

theorem run_releases (coin ω) (B) : (releases B).run (S.device coin ω) =
    ((B.run fun p => S.sign ω p (coin p)).1.map (true, ·), (B.run fun p => S.sign ω p (coin p)).2) := by
  induction B with
  | done o => rfl
  | ask p k ih => simp only [releases, Strat.run, ih]; rfl

/-- The note's game contains EUF-CMA: the forger reads the public keys off the data of Up and releases what it asks. -/
theorem contains (q) (B : (Fin U → L → K) → Strat _ _ _) (hB : ∀ pk, (program (B pk)).Cost signs q) :
    chance ((scheme S).euf fun pk => program (B pk)) ≤
      ENNReal.ofReal (pr fun s : S.Tables => S.Forge s.1 s.2 q fun up => releases (B fun u => (up u (head S.P 0 [])).1)) := by
  refine (euf_program ..).trans_le (ofReal_le_ofReal (pr_mono fun s h => ?_))
  simp only [Scheme.Forge, Scheme.play, run_releases, List.map_map]
  exact ⟨within (by simpa using run_length _ _ _ (hB _)), fun r => h.1 (by have := r.1; simp only [List.mem_map, Prod.mk.injEq, true_and, exists_eq_right] at this; exact this), h.2⟩

/-- Theorem 7 for every standard forger `A` with `q` signing queries; the reductions run `A` with its coins fixed. -/
theorem bound (hP : Shape S.P) (s₀) (q) (A) (hA : ∀ pk, (A pk).Cost signs q) : ∃ d : _ → _, Fixes A d ∧
    let B : Scheme.Forger n K L X Rnd Msg C U := fun up => releases (strategy s₀ (d fun u => (up u (head S.P 0 [])).1))
    chance ((scheme S).euf A) ≤ ENNReal.ofReal (pr (fun s : S.Tables => S.Cover s.1 s.2 q (S.toCover B))
      + 2 * pr (fun s : S.Tables => S.Found s.1 s.2 (S.toFinder B)) + pr fun s : S.Tables => S.HasLonely s.2) := by
  obtain ⟨d, hd, le⟩ := euf_le (T := S.Tables) _ _ _ s₀ A
  exact ⟨d, hd, le.trans ((contains S q _ fun _ => cost_strategy s₀ (hd.1 _) (hA _)).trans (ofReal_le_ofReal (S.forge_le q _ hP)))⟩
end Ladders

end Games.N000012
