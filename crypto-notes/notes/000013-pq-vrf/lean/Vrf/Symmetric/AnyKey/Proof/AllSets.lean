import Vrf.Symmetric.AnyKey.Proof.OnBytes
/-! # One key under the three sets -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom AsconVrf Function Effort
open Common hiding beside right
open Cipher (Dg)
def joint {Z : Type} {V V₁ V₂ : Z → Type} (e : (z : Z) → V z ≃ V₁ z × V₂ z) (z : Z) : Prog (Z ⊕ Z) (Two V₁ V₂) (V z) := do
  let a ← call (R := Two V₁ V₂) (.inl z)
  let b ← call (R := Two V₁ V₂) (.inr z)
  pure ((e z).symm (a, b))
/-- A random oracle whose answers are pairs is a pair of random oracles. -/
theorem Via.split {Z : Type} {V V₁ V₂ : Z → Type} (e : (z : Z) → V z ≃ V₁ z × V₂ z) {ν ν₁ ν₂}
    (h : ∀ z, ν z = (ν₁ z).bind fun a => (ν₂ z).map fun b => (e z).symm (a, b)) :
    Via (.random ν) (beside (.random ν₁) (.random ν₂)) (joint e) := fun α p => ext_mean fun φ => by
  rw [Proof.mean_beside, Env.mean_law]
  refine (mean_pure ..).trans (.trans ?_ (mean_pure ..).symm)
  refine .trans ?_ (mean_pure ..).symm
  refine .trans ?_ (congrArg (mean · _) (lawWith_via ..).symm)
  let abs (T : Tab V) : Tab V₁ × Tab V₂ := (fun z => (T z).map fun v => (e z v).1, fun z => (T z).map fun v => (e z v).2)
  have := lawWith_abs (h := ro ν) abs (h' := fun z t => lawWith (Proof.both' (.random ν₁) (.random ν₂)) (joint e z) t) (fun z T => by
    show _ = ((ro ν₁ z (abs T).1).map fun r => (r.1, r.2, (abs T).2)).bind fun r : V₁ z × Tab V₁ × Tab V₂ =>
      ((ro ν₂ z r.2.2).map fun u => (u.1, r.2.1, u.2)).bind fun u : V₂ z × Tab V₁ × Tab V₂ => PMF.pure ((e z).symm (r.1, u.1), u.2)
    cases t : T z with
    | some v =>
      rw [ro_some ν t, ro_some ν₁ (v := (e z v).1) (by simp [abs, t]), PMF.pure_map, PMF.pure_map, PMF.pure_bind,
        ro_some ν₂ (v := (e z v).2) (by simp [abs, t]), PMF.pure_map, PMF.pure_bind]
      simp
    | none =>
      rw [ro_none ν t, ro_none ν₁ (by simp [abs, t]), h, PMF.map_comp, PMF.map_bind, PMF.map_comp, PMF.bind_map]
      refine congrArg _ (funext fun a => ?_)
      simp only [comp]
      rw [ro_none ν₂ (by simp [abs, t]), PMF.map_comp, PMF.map_comp, PMF.bind_map, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun b => congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ ?_)))
      all_goals funext y; by_cases i : y = z
      all_goals first | (subst i; simp [abs]) | simp [abs, i]) p fun _ => none
  exact .trans (mean_map _ (fun r : α × Tab V => (r.1, abs r.2)) fun r => φ r.1).symm (congrArg (mean · _) this)
namespace Coded
variable (s : Size) {In : Type} {bytes : In → Bytes}
abbrev More : Use × Bytes ⊕ Bytes → Type := Two (fun z => {i : Fin z.1.wide // z.1.bits s ≤ i} → F2) fun _ => Unit
def More.law : (z : Use × Bytes ⊕ Bytes) → PMF (More s z) | .inl _ => unif (_ → F2) | .inr _ => unif Unit
def cut : (z : Use × Bytes ⊕ Bytes) → WideHashes z ≃ Hashes s z × More s z
  | .inl z => ⟨fun v => (v ∘ Fin.castLE (z.1.le_wide s), fun i => v i.1), fun y i => if h : i.val < z.1.bits s then y.1 ⟨i, h⟩ else y.2 ⟨i, not_lt.1 h⟩,
      fun v => funext fun i => by dsimp only; split <;> rfl,
      fun y => Prod.ext (funext fun i => dif_pos i.2) (funext fun i => dif_neg (not_lt.2 i.2))⟩
  | .inr _ => (Equiv.prodPUnit _).symm
def widen : (y : Raw) → Prog (Raw ⊕ Use × Bytes ⊕ Bytes) (Two (Ans s) (More s)) (Wide y)
  | .inl z => do
    let a ← call (R := Two (Ans s) (More s)) (.inl (.inl z)); let b ← call (R := Two (Ans s) (More s)) (.inr z); pure ((cut s z).symm (a, b))
  | .inr c => call (R := Two (Ans s) (More s)) (.inl (.inr c))
theorem via_widen : Via wideWorld (beside (world s) (.random (More.law s))) (widen s) := by
  have l (α β γ : Type) {_ : Fintype α} {_ : Fintype β} {_ : Fintype γ} [Nonempty α] [Nonempty β] [Nonempty γ] (e : α ≃ β × γ) :
      unif α = (unif β).bind fun a => (unif γ).map fun b => e.symm (a, b) := by
    rw [← unif_map_equiv e.symm, unif_prod, PMF.map_bind]; simp only [PMF.map_comp]; rfl
  refine (((Via.split (cut s) (ν := WideHashes.law) (ν₁ := Hashes.law s) (ν₂ := More.law s) fun
    | .inl z => l (Bits _) (Bits _) (_ → F2) (cut s (.inl z)) | .inr x => l Dg Dg Unit (cut s (.inr x))).onLeft ciphers).trans (shift _ _ _)).congr fun y => ?_
  rcases y with z | c <;> simp only [Proof.onLeft, left, via_bind, via_call, via_pure, widen, joint]
theorem down_widen (g) : ∀ y, down (widen s) g y = (match y with
    | .inl z => (fun a => (cut s z).symm (a, g z)) <$> call (R := Ans s) (.inl z) | .inr c => call (R := Ans s) (.inr c) : Prog Raw (Ans s) (Wide y))
  | .inl _ | .inr _ => rfl
theorem trim_down (g y) : (trim s y).via (down (widen s) g) = call y := by
  rcases y with (z | x) | c
  · rw [trim, via_map, via_call, down_widen, Functor.map_map]
    exact (congrArg (· <$> _) (funext fun a => congrArg Prod.fst ((cut s (.inl z)).apply_symm_apply (a, g _)))).trans (id_map _)
  · rfl
  · rfl
theorem undo {α} (g) (p : Prog Raw (Ans s) α) : (p.via (trim s)).via (down (widen s) g) = p := by
  rw [via_via, funext (trim_down s g), via_self]
theorem noDraw_trim : ∀ y, NoDraw (trim s y) | .inl (.inl _) | .inl (.inr _) | .inr _ => fun _ => trivial
/-- The true output, read through the oracles of a set. -/
def trueAt (pk : {x : Bytes // x.length = 56}) (x : In) : Prog Raw Wide (Option Bytes) :=
  (((writing s bytes).truth ((aesFrame In (P s In)).truth.hashed _)).at' pk x).via (trim s)
theorem truth_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z)) (he h₁ h₂ pk x) :
    ((frame X In e he h₁ h₂).truth.hashed Dg).at' pk x =
      (((frame X In call (fun _ => Hop.noDraw_call _) h₁ h₂).truth.hashed Dg).at' pk x).via (Proof.onLeft (Via.onRight e)) := by
  simp only [Truth.hashed, Normal.outer_pure, Frame.truth, via_bind, left, run, via_via, via_call, via_pure, Proof.onLeft]
  refine congrArg₂ (· >>= ·) (congrArg₂ (· >>= ·) (congrArg (Prog.via · _) (funext fun z => ?_)) rfl) (funext fun o => ?_)
  · cases z <;> simp only [via_via, via_call, Core.right, Via.onRight]
  · cases o
    · rfl
    · simp only [Option.elim_some, via_map, Core.right, via_call, Proof.onLeft]
attribute [local irreducible] NoDraw in
theorem trueAt_eq (s' pk x) : trueAt s (bytes := bytes) pk x = trueAt s' (bytes := bytes) pk x := by
  have key (s : Size) : trueAt s (bytes := bytes) pk x = Option.map str <$> (((frame expand In call (fun _ => Hop.noDraw_call _) plain_stream
      plain_stream).truth.hashed Dg).at' (keyAt pk) x).via fun z => ((Proof.onLeft (Via.onRight (shared (P s In))) z).via (layer s bytes)).via (trim s) := by
    simp only [trueAt, Writing.truth, writing, layer_plain s, implies_true, if_true, via_map]
    rw [← via_via, ← via_via, ← truth_via expand (shared (P s In)) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim))]
    rfl
  rw [key, key]
  refine congrArg (fun k => _ <$> Prog.via k _) (funext fun z => ?_)
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | c | c) | ⟨⟨_, _⟩, _⟩
  any_goals rfl
  exact c.elim
theorem noDraw_written {Q' G Z W P K Y : Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel}
    {Γ : Nizk.System rel V P K} (C : Writing (F.scheme Γ Y) R') (h : ∀ z, NoDraw (C.layer z)) (hv : ∀ s π, NoDraw (Γ.verify s π)) (pk x π) :
    NoDraw (C.scheme.verify pk x π) := by
  dsimp only; cases C.decode π
  exacts [trivial, noDraw_map _ (Hop.noDraw_via (F.noDraw_hashed hv ..) h)]
theorem noDraw_scheme (pk x π) : NoDraw ((scheme s bytes).verify pk x π) :=
  noDraw_written (aesFrame In (P s In)) (writing s bytes) (layer_plain s)
    (fun t π => (congrArg NoDraw (verify_eq s t π)).mpr (brief_cipher (P := P s In) Stmt.name t π).1) pk x π
theorem allSets (H : Cipher.SoundNamed) : AllSets := fun In bytes hb => by
  intro b
  let T : (anySet bytes).Truth := ⟨trueAt .fast (bytes := bytes), fun _ _ => Hop.noDraw_via (Truth.plain ..) (noDraw_trim _)⟩
  have hE : Quantum.Tabled wideWorld all :=
    Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _) (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))) _
  have nv (c : (anySet bytes).Claim) : NoDraw ((anySet bytes).verify c.1 c.2.1 c.2.2) := Hop.noDraw_via (noDraw_scheme ..) (noDraw_trim _)
  have wrong (e : Effort) m A (f : e.Fits all (A ())) (l : Short m A) : (anySet bytes).wrong wideWorld T A ≤ b e m := by
    let bad (c : (anySet bytes).Claim) : Prog Raw Wide Prop := do
      let v ← (anySet bytes).verify c.1 c.2.1 c.2.2; let t ← T.at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)
    have nb (c) : NoDraw (bad c) := noDraw_bind (nv c) fun _ => noDraw_bind (T.plain ..) fun _ => trivial
    let part (s : Size) : Prog Raw Wide Prop := A () >>= fun l => anyOf (l.filter (·.2.2.1 = s)) bad
    have each (s : Size) : wideWorld.Pr (part s) ≤ crateErr (P s In) e m := by
      refine (via_widen s).le (Quantum.Lifting.tabled_random ..) fun g => le_of_eq_of_le ?_ ((onBytes H s In bytes hb).2.2.1.wrong e m
        (fun _ => (fun l => (l.filter (·.2.2.1 = s)).map fun c => (c.1, c.2.1, c.2.2.2)) <$> (A ()).via (down (widen s) g))
        (fits_of_has (((has_of_fits f).via fun y => ?_).map _))
        (Nizk.leaves_map_iff.2 (Nizk.leaves_mono (Nizk.leaves_via l _) fun _ h => by
          rw [List.length_map]; exact (List.length_filter_le ..).trans h)))
      · simp only [Verifier.wrong]
        rw [via_bind, bind_map_left]
        refine congrArg (fun k => Env.Pr _ (_ >>= k)) (funext fun l => ?_)
        rw [via_anyOf]
        have : ∀ c ∈ l.filter (·.2.2.1 = s), c.2.2.1 = s := fun c h => by simpa using (List.mem_filter.1 h).2
        generalize l.filter _ = l at this
        induction l with
        | nil => rfl
        | cons c l ih =>
          obtain ⟨pk, x, s', π⟩ := c
          obtain rfl : s' = s := this _ (List.mem_cons_self ..)
          refine congrArg₂ (fun p q => p >>= fun a => q >>= fun b => pure (a ∨ b)) ?_ (ih fun c h => this c (List.mem_cons_of_mem _ h))
          refine (via_bind ..).trans (congrArg₂ (· >>= ·) (undo s' g _) (funext fun v => (via_bind ..).trans
            (congrArg₂ (· >>= ·) ((congrArg _ (trueAt_eq .fast s' pk x)).trans (undo s' g _)) rfl)))
      · rw [down_widen]; rcases y with z | c
        exacts [(reads_call rfl le_rfl).map _, reads_call rfl le_rfl]
    have sum := (steady_of_tabled hE).five (p₁ := A () >>= fun l => anyOf l bad) (p₂ := part .recommended) (p₃ := part .fast)
      (p₄ := part .slow) (p₅ := part .slow) (a₁ := 1) (a₂ := -1) (a₃ := -1) (a₄ := -1) (a₅ := 0) (c := 0) fun g => by
      have : fixed g (A () >>= fun l => anyOf l bad) True ≤ fixed g (part .recommended) True + fixed g (part .fast) True + fixed g (part .slow) True := by
        simp only [part, Math.fixed_seq (p := A ()), ← mean_ind_true, mean_bind, ← mean_add]
        refine mean_mono _ fun l _ => ?_
        simp only [mean_ind_true, fixed_true _ (noDraw_anyOf nb _), val_anyOf]
        by_cases h : ∃ c ∈ l, val g (bad c)
        · obtain ⟨c, m, h⟩ := h
          have one : ind (∃ a ∈ l.filter (·.2.2.1 = c.2.2.1), val g (bad a)) = 1 := ind_pos ⟨c, List.mem_filter.2 ⟨m, by simp⟩, h⟩
          refine (ind_le_one _).trans (one.ge.trans ?_)
          cases c.2.2.1
          exacts [le_add_right le_self_add, le_add_right le_add_self, le_add_self]
        · exact (ind_neg h).le.trans zero_le
      have := ENNReal.toReal_mono (by simp [PMF.apply_ne_top]) this
      rw [ENNReal.toReal_add (by simp [PMF.apply_ne_top]) (PMF.apply_ne_top _ _), ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at this
      simp only [Math.fixed_pr]; linarith
    have := each .recommended; have := each .fast; have := each .slow
    show wideWorld.Pr (A () >>= fun l => anyOf l bad) ≤ _ + _ + _
    linarith
  refine ⟨T, fun s _ _ => trueAt_eq .fast s .., wrong, fun e A f => ?_⟩
  have u : (anySet bytes).pair.run A () = (fun c => [c.1, (c.1.1, c.1.2.1, c.2)]) <$> A () := by
    change (A ()).serve (fun x s => (·, s) <$> call x) () >>= (fun r => pure _) = _
    rw [serve_still (fun x => call x), via_self, bind_map_left]; rfl
  refine ((Proof.forksAreWrong _ _ _ hE).1 (anySet bytes) T A).trans (wrong _ 2 _ ?_ ?_)
  · rw [u]; exact fits_of_has ((has_of_fits f).map _)
  · rw [Short, u]; exact Hop.leaves_map _ fun _ => le_rfl
end Coded
end Vrf.Symmetric
