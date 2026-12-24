import Frm.Cma
/-! The game of forgery in note 000010, played on the single-party scheme with approvals, contains the EUF-CMA game. Core Lean. -/
namespace Games.N000010
open Skel Skel.Prog Skel.Dist Comp Classical Frm Frm.Ev
variable {Pt Pb In HX HY K Out α : Type}

/-- All parties of `W` approve `m`. -/
def approve (m : In) (c : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α) : List Pt → Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α
  | [] => c
  | j :: W => .ask (.inl (.approve (j, m, none))) fun _ => approve m c W
/-- A forger of the EUF-CMA game among the parties: `W` approves each message that it asks for, and it names the party `i`. -/
def among (W : List Pt) (i : Pt) : Prog (HX ⊕ In) (HY ⊕ Out) (In × Out) → Prog (TQ Pt In HX) (TA Pt Pb In Out HY) (Pt × In × Out)
  | .ret o => .ret (i, o)
  | .ask (.inl x) k => .ask (.inr (.hash x)) fun | .inr (.y y) => among W i (k (.inl y)) | _ => Prog.fail
  | .ask (.inr m) k => approve m (.ask (.inr (.eval m)) fun | .inr (.out o) => among W i (k (.inr o)) | _ => Prog.fail) W
  | .coin d k => .coin d fun b => among W i (k b)
def fromCma (W : List Pt) (i : Pt) (B : Pb → Prog (HX ⊕ In) (HY ⊕ Out) (In × Out)) : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) (Pt × In × Out) :=
  .ask (.inr .pub) fun | .inr (.pub p) => .ask (.inr (.give i)) fun _ => among W i (B p) | _ => Prog.fail

variable (F : Alg K Pb In Out HX HY) (P : Pol Pt) (once : Bool) (u : List HY) (vf : Pb → In → Out → Prog HX HY Bool)

theorem E_approve (m : In) (c : Prog _ _ α) (W : List Pt) (l k τ v g) :
    ((approve m c W).run (wrap note (sS F P once u)) (l, k, τ, l, v)).E g =
      let l' := (W.map (·, m, none)).reverse ++ l
      (c.run (wrap note (sS F P once u)) (l', k, τ, l', v)).E g := by
  induction W generalizing l with
  | nil => rfl
  | cons j W ih => simp only [approve, Prog.run, E_bind, E_note, noted, s_approve, ih]; simp

theorem signed_iff {W : List Pt} (hW : P.ok W) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) {l : List (Appr Pt In)} {a : List In}
    (h1 : ∀ x ∈ l, x.2.1 ∈ a) (h2 : ∀ m ∈ a, ∀ j ∈ W, (j, m, none) ∈ l) (m) : P.Signed once l m ↔ m ∈ a := by
  constructor
  · rintro ⟨V, o, g⟩
    obtain ⟨j, hj, c⟩ := hP V o
    cases once
    · obtain ⟨_, _, _, e⟩ := g; exact e.elim (h1 _) (h1 _)
    · exact (g j hj c).elim (h1 _) (h1 _)
  · intro h
    obtain ⟨j, hj, c⟩ := hP W hW
    refine ⟨W, hW, ?_⟩
    cases once
    · exact ⟨j, hj, c, .inl (h2 m h j hj)⟩
    · exact fun j hj _ => .inl (h2 m h j hj)

/-- If some set of parties may sign and each such set has an honest member, every forger of the EUF-CMA game wins as often in `Frm.forge`. -/
theorem forge_contains {W : List Pt} (hW : P.ok W) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (i : Pt) (B) :
    forge P once vf (F.res P once u) (fromCma W i B) = cma F vf u B := by
  rw [forge_eq, cma_eq]
  refine E_congr _ fun k => ?_
  simp only [fromCma, Prog.run, E_bind, E_note, noted, s_pub, s_give]
  have h1 : ∀ x ∈ ([] : List (Appr Pt In)), x.2.1 ∈ ([] : List In) := nofun
  have h2 : ∀ m ∈ ([] : List In), ∀ j ∈ W, (j, m, none) ∈ ([] : List (Appr Pt In)) := nofun
  generalize B (F.pub k) = T, ([] : List (Appr Pt In)) = l, ([] : List In) = a, ([] : Table HX HY) = τ at h1 h2 ⊢
  induction T generalizing l a τ with
  | ret o =>
    simp only [among, Prog.run, E_pure, lastL, lastR, endL]
    rw [E_bind, s_key, if_pos (List.mem_singleton.2 rfl)]
    dsimp only
    simp only [signed_iff P once hW hP h1 h2]
    split
    · rw [E_ret, E_ret]
    · exact E_viaHash F P once u _ k τ _ _ fun b => ind b
  | ask q c ih =>
    rcases q with x | m
    · simp only [among, Prog.run, E_bind, E_note, noted, s_hashR]
      simp only [lo, E_wrap, signer, call, E_run_map, Prog.run, E_bind, E_pure]
      exact E_congr _ fun r => ih _ _ _ _ h1 h2
    · have h1' : ∀ x ∈ (W.map (·, m, none)).reverse ++ l, x.2.1 ∈ m :: a := by grind
      have h2' : ∀ m' ∈ m :: a, ∀ j ∈ W, (j, m', none) ∈ (W.map (·, m, none)).reverse ++ l := by grind
      rw [among]
      refine (E_approve F P once u ..).trans ?_
      simp only [Prog.run, E_bind, E_note, noted, s_eval, if_pos ((signed_iff P once hW hP h1' h2' m).2 List.mem_cons_self)]
      simp only [lo, E_wrap, signer, E_run_map]
      exact E_congr _ fun r => ih _ _ _ _ h1' h2'
  | coin d c ih => simp only [among, Prog.run, E_bind]; exact E_congr _ fun b => ih _ _ _ _ h1 h2

end Games.N000010
