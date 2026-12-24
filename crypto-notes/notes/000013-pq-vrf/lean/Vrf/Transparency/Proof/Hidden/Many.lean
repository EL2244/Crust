import Vrf.Transparency.Proof.Hidden.Once
import Vrf.Transparency.Statement.HiddenMany
/-! # All hidden entries in one step -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable (hidden : X → Prop) (h : Host (BR X Key S F Sh C P Sd V N) ρ) (c : Cipher Key F Sh)
def ptsAll (s : Pts S F) (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N (Fin 4 → F) := (s (p, y)).elim (points p y) pure
def sowAll : (x : Mid X S F Sh C P Sd Z N) → List (Fin 4 → F × F) × List (Pk S F × F) × Pts S F → Below X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x × List (Fin 4 → F × F) × List (Pk S F × F) × Pts S F)
  | .inl (pt z), s => (·, s.1, z :: s.2.1, s.2.2) <$> ptsAll s.2.2 z.1 z.2
  | .inl q, s => (·, s) <$> call q
  | .inr (j, late, hid, p, y), s =>
    match (if New late hid (p, y) s.2.1 then s.1 else []) with
    | w :: ws => (fun h₀ => ((c.cut 0, Fin.cons h₀ fun k => (w k).1, fun k => (w k).2), ws, (p, y) :: s.2.1,
        fun z => if z = (p, y) then some fun k => (w k).1 else s.2.2 z)) <$> firstPoint p y
    | [] => (·, s.1, (p, y) :: s.2.1, s.2.2) <$> blind c late hid <$> (ptsAll s.2.2 p y >>= sealAt c j late p y)
theorem sowAll_other {q : BQ X S F Sh C P Sd Z N} (o : ∀ z, q ≠ pt z) (s) : sowAll (Key := Key) (V := V) c (.inl q) s = (·, s) <$> call q := by
  rcases q with ((((_ | z | _) | _) | _) | _ | _ | _ | _) <;> first | rfl | exact (o _ rfl).elim
theorem plantedAll_wipe (T : Server X Key S F Sh C P Sd V N α) (ws) : plantedAll c ws (T.via (wipe c)) = Prod.fst <$> T.serve (sowAll c) (ws, [], fun _ => none) := by
  rw [plantedAll, serve_via]
  congr 2; funext x s
  rcases x with (((((_ | z | _) | _) | _) | _ | _ | _ | _) | ⟨j, late, hid, p, y⟩)
  iterate 9 exact serve_call ..
  simp only [wipe, serve_map, serve_call, sowAll, ptsAll]
  have nw : (late ∧ hid ∧ (p, y) ∉ s.2.1) = New late hid (p, y) s.2.1 := rfl
  simp only [nw]
  by_cases e : New late hid (p, y) s.2.1
  · obtain ⟨rfl, rfl, -⟩ := id e
    simp only [e, if_true]
    split <;> simp [blind, *]
  · simp [e]
theorem keeps_sowAll [Inhabited C] {hidden} (ws) {T : Server X Key S F Sh C P Sd V N α} (h : (orderM Key V hidden).Keeps (fun _ _ => True) T ([], [])) :
    (orderB Key V hidden).Keeps (fun _ _ => True) (Prod.fst <$> T.serve (sowAll c) (ws, [], fun _ => none)) ([], []) := by
  refine .map (keeps_serve (fun x t m m' s o => ?_) _ _ h ⟨fun _ => id, fun _ => id⟩)
  have pt p y : (orderB Key V hidden).Keeps (fun _ m'' => m'' = m') (ptsAll t.2.2 p y : Below X Key S F Sh C P Sd V N _) m' := by
    unfold ptsAll; cases t.2.2 (p, y); exacts [⟨trivial, fun _ => rfl⟩, rfl]
  induction x using cases_mid with
  | h₁ z => exact .map ((pt ..).mono fun _ _ e => e ▸ s)
  | h₂ q o' => rw [sowAll_other c o']; exact .map (.call (s.ok o) fun _ => s.next _)
  | h₃ j late hid p y =>
    rw [sowAll]; split
    · exact ⟨trivial, fun _ => s.skip ..⟩
    · exact .map (.map ((pt ..).bind fun _ _ e => e ▸ keeps_sealAt c s o _))
/-- The table with the points that were set. -/
def atop (s T : Pts S F) : Pts S F := fun z => (s z).or (T z)
theorem mean_ptsAll (s : Pts S F) (p y) (u : ρ × Pts S F) (ψ : _ → ℝ≥0∞) :
    mean (lawWith (W hidden h) (points p y : Below X Key S F Sh C P Sd V N _) (u.1, atop s u.2)) ψ =
    mean (lawWith (W hidden h) (ptsAll s p y : Below X Key S F Sh C P Sd V N _) u) fun r => ψ (r.1, r.2.1, atop s r.2.2) := by
  unfold ptsAll
  rcases e : s (p, y) with _ | v
  · simp only [Option.elim, mean_points]
    rcases e' : u.2 (p, y) with _ | w
    · rw [ro_none _ e', ro_none _ (show atop s u.2 (p, y) = none by simp [atop, e, e'])]
      simp only [mean_map]
      refine mean_congr _ fun v _ => congrArg (fun K => ψ (v, u.1, K)) (funext fun z => ?_)
      by_cases d : z = (p, y)
      · subst d; exact (Random.set_self ..).trans (by rw [atop, e]; exact (Random.set_self u.2 _ v).symm)
      · exact (Random.set_ne _ _ d).trans (congrArg _ (Random.set_ne u.2 v d).symm)
    · rw [ro_some _ e', ro_some _ (show atop s u.2 (p, y) = some w by simp [atop, e, e'])]; simp
  · rw [mean_points, ro_some _ (show atop s u.2 (p, y) = some v by simp [atop, e])]; simp
theorem mem_ptsAll (s : Pts S F) (p y) (u : ρ × Pts S F) : ∀ r ∈ (lawWith (W hidden h) (ptsAll s p y : Below X Key S F Sh C P Sd V N _) u).support,
    ∀ z ≠ (p, y), r.2.2 z = u.2 z := by
  intro r hr z e
  unfold ptsAll at hr
  cases e' : s (p, y) <;> rw [e'] at hr
  · rw [Option.elim, points, lawWith_call] at hr
    replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
    exact (congrFun (mem_ro _ hr).1 z).trans (Random.set_ne _ _ e)
  · rw [mem_lawWith_pure.1 hr]
def many (μ : PMF α) : ℕ → PMF (List α) | 0 => .pure [] | k + 1 => μ.bind fun a => (many μ k).map (a :: ·)
def upto (m : ℕ) (κ : (Fin 4 → F) → PMF (Fin 4 → F)) (n : ℕ) : (Fin 4 → F) → PMF (Fin 4 → F) := if n < m then κ else keyed c
theorem sowAll_gen (T : Server X Key S F Sh C P Sd V N α) (φ) (m κ) : ∀ n l s u, (∀ z ∉ l, s z = none ∧ u.2 z = none) →
    mean (many (fours κ) (m - n)) (fun ws => out (under (W hidden h) (sowAll c)) T ((ws, l, s), u) φ) =
    out (under (W hidden h) (gen c (upto c m κ))) T ((n, l), u.1, atop s u.2) φ := by
  induction T with
  | ret a => intros; simp
  | draw d k ih => intro n l s u hl; simp only [out_draw]; rw [mean_comm]; simp only [ih _ n l s u hl]
  | ask x k ih =>
    intro n l s u hl
    have far {p y} {r : (Fin 4 → F) × ρ × Pts S F} (hr : r ∈ (lawWith (W hidden h) (ptsAll s p y : Below X Key S F Sh C P Sd V N _) u).support) :
        ∀ z ∉ (p, y) :: l, s z = none ∧ r.2.2 z = none := fun z e => by
      simp only [List.mem_cons, not_or] at e
      exact ⟨(hl z e.2).1, (mem_ptsAll hidden h s p y u r hr z e.1).trans (hl z e.2).2⟩
    simp only [out_ask, mean_under]
    induction x using cases_mid with
    | h₁ z =>
      simp only [gen, sowAll, mean_lawWith_map, mean_ptsAll]; rw [mean_comm]
      exact mean_congr _ fun r hr => ih _ n _ s r.2 (far hr)
    | h₂ q o =>
      obtain ⟨g, e⟩ := W_free hidden h o
      simp only [gen_other c _ o, sowAll_other c o, mean_lawWith_map, lawWith_call, e, mean_map]; rw [mean_comm]
      exact mean_congr _ fun r hr => ih _ n _ s (r.2, u.2) hl
    | h₃ j late hid p y =>
      have real (n' : ℕ) (e : m - n' = m - n) : mean (many (fours κ) (m - n)) (fun ws => mean (lawWith (W hidden h)
            (blind c late hid <$> (ptsAll s p y >>= sealAt c j late p y) : Below X Key S F Sh C P Sd V N _) u) fun r =>
            out (under (W hidden h) (sowAll c)) (k r.1) ((ws, (p, y) :: l, s), r.2) φ) =
          mean (lawWith (W hidden h) (blind c late hid <$> (points p y >>= sealAt c j late p y) : Below X Key S F Sh C P Sd V N _) (u.1, atop s u.2)) fun r =>
            out (under (W hidden h) (gen c (upto c m κ))) (k r.1) ((n', (p, y) :: l), r.2) φ := by
        simp only [mean_lawWith_map, mean_lawWith_seq, mean_ptsAll]; rw [mean_comm]
        refine mean_congr _ fun r hr => ?_
        obtain ⟨g, e'⟩ := sealAt_free hidden h c j late p y r.1
        simp only [e']; rw [mean_comm, ← e]
        exact mean_congr _ fun a _ => ih _ n' _ s (a.2, r.2.2) (far hr)
      by_cases e : New late hid (p, y) l
      · by_cases lt : n < m
        · simp only [gen, sowAll, e, if_true, upto, lt, show m - n = m - (n + 1) + 1 by omega, many, fours, mean_bind, mean_map,
            mean_lawWith_map, mean_first, mean_rand, ro_none _ (show atop s u.2 (p, y) = none by simp [atop, hl _ e.2.2])]
          refine mean_congr _ fun a _ => Eq.trans (mean_congr _ fun v _ => mean_comm ..) ((mean_comm ..).trans ?_)
          refine mean_congr _ fun r _ => mean_congr _ fun v _ => (ih _ (n + 1) _ _ (r.2, u.2) fun z d => ?_).trans ?_
          · simp only [List.mem_cons, not_or] at d; simp [d.1, hl z d.2]
          · congr 3; funext z
            by_cases d : z = (p, y)
            · subst d; simp only [atop, if_true]; exact (Random.set_self (atop s u.2) _ a).symm
            · simp only [atop, d, if_false]; exact (Random.set_ne (atop s u.2) a d).symm
        · have := real (n + 1) (by omega)
          obtain ⟨rfl, rfl, -⟩ := id e
          simp only [show m - n = 0 by omega, many, mean_pure] at this
          simp only [gen, sowAll, e, if_true, upto, lt, if_false, show m - n = 0 by omega, many, mean_pure]
          rw [mean_lawWith_map]; refine this.trans ?_; rw [mean_lawWith_map (p := rand ..)]
          simp only [_root_.map_bind, mean_lawWith_seq, mean_points, mean_late, mean_rand]
      · simp only [gen, sowAll, e, if_false]
        simpa only [mean_lawWith_map] using real n rfl
end Vrf.Transparency.Anchored
