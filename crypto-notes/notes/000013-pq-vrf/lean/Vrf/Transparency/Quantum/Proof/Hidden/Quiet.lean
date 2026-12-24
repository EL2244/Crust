import Vrf.Transparency.Quantum.Proof.Hidden.Late
import Vrf.Transparency.Proof.Hidden.Run
/-! # The two ends of the game on entry keys -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function Anchored
open scoped ENNReal
section
variable {Q Pl F α : Type} {A : Q → Type}
def play (g : Pl → Prog Q A (Fin 4 → F)) : (c : Q ⊕ Pl) → List Pl → Prog Q A (Two A (fun _ => Option (Fin 4 → F)) c × List Pl)
  | .inl c, l => (·, l) <$> call c
  | .inr z, l => if z ∈ l then pure (none, l) else (fun v => (some v, z :: l)) <$> g z
theorem left_play (g : Pl → Prog Q A (Fin 4 → F)) (p : Prog Q A α) (l) : (left p).serve (play g) l = (·, l) <$> p := by
  rw [left, serve_via]; simp only [serve_call, play]; rw [serve_still, via_self]
theorem sealing_eq {Key : Type} [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key] (E : Env Q A) (pt f D) : sealing (Pl := Pl) (Key := Key) (F := F) E pt f D =
    E.Pr (Prod.fst <$> D.serve (play fun z => do let h ← pt z; let k ← sample (unif Key); pure fun i => f k (h i)) []) -
    E.Pr (Prod.fst <$> D.serve (play fun _ => sample (unif _)) []) := by
  unfold sealing; congr 4
theorem fst_abs {Q' σ τ : Type} {A' : Q' → Type} (abs : σ → τ) {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {h' : (x : Q) → τ → Prog Q' A' (A x × τ)}
    (Inv : σ → Prop) (p : Prog Q A α) {s : σ} {t : τ} (hs : Inv s) (ht : abs s = t) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    (e : ∀ x s, Inv s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) :
    (fun a => a.1) <$> p.serve h s = (fun a => a.1) <$> p.serve h' t := by
  rw [← ht, ← serve_abs_inv abs keep e p hs, Functor.map_map]
end
variable {X Key S F Sh C Sd Z P α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable (c : Cipher Key F Sh)
/-- The values of each new late hidden entry come from `g`. Only sealed places are noted. -/
def quiet (g : Pk S F × F → Below X Key S F Sh C P Sd V N (Fin 4 → F)) : (x : Mid X S F Sh C P Sd Z N) → List (Pk S F × F) →
    Below X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd V N x × List (Pk S F × F))
  | .inl q, s => (·, s) <$> call q
  | .inr (j, late, hid, p, y), s => (·, (p, y) :: s) <$>
    if New late hid (p, y) s then do
      let h ← points p y; let h₀ ← firstPoint p y; let v ← g (p, y); pure (c.cut 0, Fin.cons h₀ h, v)
    else blind c late hid <$> (points p y >>= sealAt c j late p y)
theorem keeps_quiet [Inhabited C] (hidden : X → Prop) {g : Pk S F × F → Below X Key S F Sh C P Sd V N (Fin 4 → F)}
    (hg : ∀ z m, (orderB Key V hidden).Keeps (fun _ m' => m' = m) (g z) m) {M : Server X Key S F Sh C P Sd V N α}
    (h : (orderM Key V hidden).Keeps (fun _ _ => True) M ([], [])) :
    (orderB Key V hidden).Keeps (fun _ _ => True) (Prod.fst <$> M.serve (quiet c g) []) ([], []) := by
  refine .map (keeps_serve (fun x t m m' s o => ?_) _ _ h ⟨fun _ => id, fun _ => id⟩)
  rcases x with q | ⟨j, late, hid, p, y⟩
  · exact .map (.call (s.ok o) fun _ => s.next _)
  · refine .map ?_; split_ifs
    · exact ⟨trivial, fun _ => ⟨trivial, fun _ => (hg _ m').bind fun _ _ e => e ▸ s.skip ..⟩⟩
    · exact .map ⟨trivial, fun _ => keeps_sealAt c s o _⟩
variable [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd]
  (T : Tester (Anchored.Says S F Sh) (Key × Key) P V) (keep : Bool)
theorem settled_eq : settled (X := X) (C := C) (Sd := Sd) (N := N) c T keep = base (Anchored.labelling c.E) T keep := by
  funext q s
  have (idle) (hi : ∀ x, idle (.inl (.pass x)) = call x) :
      (fun r => (r.1.1, r.1.2, r.2)) <$> (((storing keep q s.1).serve (back (Anchored.labelling (C := C) (P := P) (Sd := Sd) c.E) T false N) s.2).via idle :
        Prog _ (All.Ans X S F C P Sd V) _) = base (Anchored.labelling c.E) T keep q s := by
    have := base_serve (Anchored.labelling c.E) T keep (h := fun x (u : Unit) => (·, u) <$> idle x) (fun x _ => by rw [hi]) q s ()
    rw [serve_still] at this
    simpa [Functor.map_map] using congrArg ((fun r => (r.1.1.1, r.1.1.2, r.1.2)) <$> ·) this
  exact this _ fun _ => rfl
theorem sealer_play (gw : Pk S F × F → Prog _ (All.Ans X S F C P Sd V) (Fin 4 → F)) (gb : Pk S F × F → Below X Key S F Sh C P Sd V N (Fin 4 → F))
    (hg : ∀ z s, (gb z).serve (base (Anchored.labelling c.E) T keep) s = (·, s) <$> gw z) (M : Server X Key S F Sh C P Sd V N Prop) :
    Prod.fst <$> (sealer c T keep (M.via (wipe c))).serve (play gw) [] =
    Prod.fst <$> (Prod.fst <$> M.serve (quiet c gb) []).serve (base (Anchored.labelling c.E) T keep) (Base.first T) := by
  simp only [sealer, settled_eq, serve_map, Functor.map_map]
  rw [serve_via, serve_serve_pair, serve_serve_pair]
  have lp {β} (B : Below X Key S F Sh C P Sd V N β) (s l) :
      (B.serve (fun q s => left (base (Anchored.labelling c.E) T keep q s)) s).serve (play gw) l =
      (·, l) <$> B.serve (base (Anchored.labelling c.E) T keep) s := by
    rw [← left_play gw]; simp only [left, via_serve]
  simp only [Functor.map_map]
  refine fst_abs (fun u => (u.1.2, u.1.1)) (fun u => u.2 ⊆ u.1.2) M (fun _ => id) rfl ?_ ?_
  · rintro (q | ⟨j, late, hid, p, y⟩) ⟨⟨s, l⟩, l'⟩ i <;> simp only [wipe, serve_map, serve_call, left_play, Functor.map_map]
    · exact Hop.leaves_map _ fun _ => i
    · split_ifs with e
      · have n : (p, y) ∉ l' := fun h => e.2.2 (i h)
        simp only [serve_seq, lp, serve_call, bind_map_left, Functor.map_map, _root_.map_bind, serve_pure, map_pure,
          LawfulMonad.bind_assoc, pure_bind, play, if_neg n]
        exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
          Hop.leaves_bind (Hop.leaves_true _) fun _ _ => List.cons_subset_cons _ i
      · simp only [serve_map, lp, Functor.map_map]
        exact Hop.leaves_map _ fun _ => List.subset_cons_of_subset _ i
  · rintro (q | ⟨j, late, hid, p, y⟩) ⟨⟨s, l⟩, l'⟩ i <;> simp only [wipe, serve_map, serve_call, left_play, quiet, Functor.map_map]
    by_cases e : late = true ∧ hid = true ∧ (p, y) ∉ l
    · have n : (p, y) ∉ l' := fun h => e.2.2 (i h)
      rw [if_pos e, if_pos (show New late hid (p, y) l from e)]
      simp only [serve_seq, lp, serve_call, bind_map_left, Functor.map_map, _root_.map_bind, serve_pure, map_pure,
        hg, LawfulMonad.bind_assoc, pure_bind, Anchored.blind, e.1, e.2.1, and_self, if_true, Option.getD_some, play, if_neg n]
    · rw [if_neg e, if_neg (show ¬ New late hid (p, y) l from e)]
      simp only [serve_map, lp, Functor.map_map]
end Vrf.Transparency.Post.Entries
