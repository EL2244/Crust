import HiddenChildCommitment.FrontReplay
import ServiceChild.ChildOracleValues
/-! Replay of the front on the list of (message, coin): no tree is left. -/
namespace CompiledCircuits.IndexedVerifierText
open TowerField TowerProofs Classical Finset IP KeccakLincheck OracleLayers Lay IndexMaps
open TowerProofs.CellExtract
variable {E α β τ : Type} [Field E] [Fintype E] [CharP E 2] (co : List K → E) (t : Text) (σ : ℕ → K)
variable (Y : E) (dE : List K → ℕ → E)
variable (R : RlS E (List K)) (x : List K) (p : E) (ti : List (Rv E)) (ab : Rv E) (ly : List (Ly E)) (li : List (Rv E))
def tiS : E × List E × E × E := (p, ti.map (·.2), ab.2, erV dE (kr p R.o ++ R.rz ++ kr (p ^ 2 ^ R.o) 9) ti (R.be x * eqT (kr (p ^ 2 ^ R.o) 9) 47) + dE ab.1 0 * (dE ab.1 1 + ab.2) + ab.2 * ab.2 * dE ab.1 1)
def lyS := let a := tiS dE R x p ti ab
  laysV R.Y dE (fun k => KeccakPerm.RC.getD (24 - R.nr + k) 0) ly (pick 0 (a.2.1.take R.o ++ (a.2.1.drop (R.o + 6)).take 4) R.σ, dt (R.U0 a), a.2.2.2 + a.2.2.1 ^ 2 * mle (a.2.1.drop (R.o + 6)) fun q => R.t3 a (R.P x · q))
variable {co t σ Y dE R x p ti ab ly li} {l l' : List Sp}
set_option quotPrecheck false in
local notation "ch" => fun c : Cell => some (co (Rows.Out.hi (c 0)).l)
/-- the port fills the steps u, s0; s1 ends the tops of tree 0 -/
theorem rn_S {tp : List K → (ℕ → E) → (ℕ → E) → E → IOP (List K) Cell (List K) Unit} {φ u s0 m s1 l1} (n : R.Num) (a : ∀ s ∈ u, s.hi = false ∧ s.cm = 0 ∧ s.ix = []) (b : s0.hi = true ∧ s0.cm = 0 ∧ s0.ix = [] ∧ s0.b = t.mb) (hx : x = (u ++ [s0]).flatMap (mw σ)) (c : nxt t σ l1 [] = some (m, s1, l) ∧ s1.cm ≠ 0 ∧ s1.ix = [] ∧ p = cw co σ s1)
    (h : Rs co t σ l (ti ++ ab :: ((ly.flatMap fun y => y.1 ++ (y.2.1 ++ [y.2.2.1, y.2.2.2])) ++ li)) l') (e : ti.length = R.o + 6 + 9 ∧ ly.length = R.nr ∧ li.length = 15 ∧ ∀ y ∈ ly, y.1.length = R.o + 4 ∧ y.2.1.length = 7) (p0 : p ≠ 0 ∧ p ≠ 1) :
    let b := lyS dE R x p ti ab ly; let q := pick 0 b.1 R.σ'; let z := (li.map (·.2)).reverse; let y := pick 0 (z.drop 5 ++ q.take R.o) R.κ
    eqT y 0 ≠ 0 → Rn t σ φ l' (σ (256 * t.mb + 168 + t.mi)) [] ((tp x (fun i => mle z (R.om (tiS dE R x p ti ab) (q.drop R.o) b.2.1) * eqT y 0 * eqT (z.take 5) i) (fun i => eqT y i / eqT y 0)
      (rV (fun _ v m r => quad v (dE m 0) (dE m 1) r) li ([], b.2.2)).2).bind fun _ => .ret x) → Rn t σ φ (u ++ s0 :: l1) 0 [] (R.V dE ch tp) := fun y0 k => by
  have : ∀ u μ w, (∀ s ∈ u, s.hi = false ∧ s.cm = 0 ∧ s.ix = []) → x = w ++ (u ++ [s0]).flatMap (mw σ) → Rn t σ φ (u ++ s0 :: l1) μ w (R.V dE ch tp) := fun u => by
    induction u with
    | cons s u ih => exact fun μ w a e => by have := a s (.head _); rw [List.cons_append, Rn, if_neg (by simp [this])]; exact ⟨this.2.1, this.2.2, ih _ _ (fun _ m => a _ (.tail _ m)) (by simpa [mw] using e)⟩
    | nil =>
      intro μ w _ z; rw [List.nil_append, Rn, if_pos b.1, nx, if_pos b.2.2.2, b.2.1, show w ++ _ = x by simpa [mw] using z.symm, b.2.2.2]
      refine ⟨_, .snd .coin, fun _ _ => ?_⟩
      simp only [pos, b.2.2.1, List.zipIdx_nil, List.flatMap_nil, Rq, if_true]
      refine rn_nxt ⟨_, by rw [decide_eq_true c.2.1]; exact .com (.snd .coin), fun y s => ?_⟩ _ _ c.1
      simp only [pos, c.2.2.1, List.zipIdx_nil, List.flatMap_nil, Rq, s.2.1, show co _ = p from c.2.2.2.symm, IP.check, if_pos p0]
      obtain ⟨_, h1, h⟩ := h.app; obtain ⟨ma, ca⟩ := ab
      cases h with | cons e1 c1 x1 h =>
      obtain ⟨_, h2, h3⟩ := h.app
      have h2 := fun rc a => Rs.lays (Y := R.Y) (dE := dE) (rc := rc) (a := a) h2 e.2.2.2; rw [e.2.1] at h2
      refine Pl.rn (co := co) (a := (_, _, _)) (f := fun e : (ℕ → E) × (ℕ → E) × E => (tp x e.1 e.2.1 e.2.2).bind fun _ => .ret x) ?_ k
      refine (.bind (.bind (h1.er (kr p R.o ++ R.rz ++ kr (p ^ 2 ^ R.o) 9) [] _ (by simp [kr_len, n.2.1, e.1, add_assoc])) (.rnd e1 c1 x1 .ret)) (.bind (h2 _ _ ((List.length_map _).trans n.2.2.2.1)) (.bind (h3.rounds e.2.2.1 ([], _)) ?_)))
      simp only [rV_fst, List.nil_append]; split; exacts [.ret, absurd y0 ‹_›]
  exact this u _ _ a hx
#print axioms rn_S
end CompiledCircuits.IndexedVerifierText
