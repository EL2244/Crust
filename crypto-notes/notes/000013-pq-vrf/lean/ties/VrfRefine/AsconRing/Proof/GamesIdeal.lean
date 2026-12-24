import VrfRefine.AsconRing.Proof.GamesMembers
/-! # The ideal game, and the claim Carries -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Vrf.Core Function Vrf.Core.Proof Vrf.Core.Proof.Blind
open Vrf.Math hiding val
variable {P Q Z A B Y α β : Type} {R : Q → Type} {V : Z → Type}
def rename (e : A → B) : (c : Q ⊕ Z ⊕ A) → Prog (Q ⊕ Z ⊕ B) (Two R (Two V fun _ => Y)) (Two R (Two V fun _ => Y) c)
  | .inl x => call (R := Two R (Two V fun _ => Y)) (.inl x)
  | .inr (.inl z) => call (R := Two R (Two V fun _ => Y)) (.inr (.inl z))
  | .inr (.inr a) => call (R := Two R (Two V fun _ => Y)) (.inr (.inr (e a)))
/-- A private table may be read at other names. -/
theorem aside_rename {e : A → B} (he : Injective e) {ν : (z : Z ⊕ A) → PMF (Two V (fun _ => Y) z)} {ν' : (z : Z ⊕ B) → PMF (Two V (fun _ => Y) z)}
    (h : ∀ z, ν (.inl z) = ν' (.inl z)) (h' : ∀ a, ν (.inr a) = ν' (.inr (e a))) (p : Prog (Q ⊕ Z ⊕ A) (Two R (Two V fun _ => Y)) α) :
    aside ν' (p.via (rename e)) = aside ν p := by
  let abs (T : (z : Z ⊕ B) → Option (Two V (fun _ => Y) z)) : (z : Z ⊕ A) → Option (Two V (fun _ => Y) z) :=
    fun | .inl z => T (.inl z) | .inr a => T (.inr (e a))
  have a : abs (fun _ => none) = fun _ => none := funext fun z => by cases z <;> rfl
  rw [aside, aside, serve_via, ← a]
  refine Eq.trans ?_ (congrArg _ (serve_abs abs (h := fun c T => (rename e c).serve (keeps ν') T) (h' := keeps ν) (fun c T => ?_) p fun _ => none))
  · rw [Functor.map_map]
  rcases c with x | z | b
  · simp only [rename, serve_call, keeps, Functor.map_map]
  · simp only [rename, serve_call, keeps, abs, h]
    cases T (.inl z)
    · simp only [Functor.map_map]; congr 1; funext v; congr 1; funext y
      rcases y with y | y
      · by_cases j : y = z
        · subst j; simp
        · simp [j]
      · simp
    · rfl
  · simp only [rename, serve_call, keeps, abs, h']
    cases T (.inr (e b))
    · simp only [Functor.map_map]; congr 1; funext v; congr 1; funext y
      rcases y with y | y
      · simp
      · by_cases j : y = b
        · subst j; simp
        · simp [j, he.ne j]
    · rfl
namespace Wire
variable {M : Ring Q R} {w : Wire M} {n : ℕ} (hw : w.Exact) (B : M.Blind n) (c : w.Code) (μ : PMF M.Out)
theorem up_rename (p : Prog _ (Two R B.V) α) : (up (w.blind B c) p).via (rename (Prod.map id w.inp)) = up B p := by
  exact (via_via ..).trans (congrArg (Prog.via · p) (funext fun z => by cases z <;> exact via_call ..))
theorem left_ideal (p : Prog Q R α) (k : Fin n → M.PK) (τ : B.τ) :
    (left p).serve (bh B μ) (k, τ) = (fun r => (r.1, k, r.2)) <$> up B (p.serve B.oracle τ) := by
  rw [left, serve_via, up, via_serve]
  exact (serve_abs (fun τ => (k, τ)) (fun x τ => (serve_call (bh B μ) (.inl x) (k, τ)).symm) p τ).symm
include hw
theorem ideal_step (x) (s : (Fin n → M.PK) × B.τ) :
    (fun r => (r.1, Prod.map (invFun w.pk ∘ ·) id r.2)) <$> (w.pass n false x).serve (bh B μ) s =
      (bh (w.blind B c) μ x (Prod.map (invFun w.pk ∘ ·) id s)).via (rename (Prod.map id w.inp)) := by
  rcases x with z | e | (⟨i, l, x, m, a⟩ | i) | p
  · erw [bh_inl, via_map, up_rename, pass, serve_call, bh_inl, Functor.map_map]; rfl
  · erw [bh_output, via_map, via_call, pass, serve_call, bh_output, Functor.map_map]
  · have j : invFun w.pk (s.1 i) ∈ l ↔ s.1 i ∈ l.map w.pk := by rw [← mem_map hw, rightInverse_invFun hw.pk.2]
    erw [bh_prove, pass, serve_seq, serve_call, bh_prove]
    by_cases e : s.1 i ∈ l.map w.pk
    · erw [if_pos e, if_pos (j.2 e), via_bind, via_call]
      erw [_root_.map_bind, LawfulMonad.bind_assoc]
      refine congrArg _ (funext fun y => ?_)
      erw [via_bind, up_rename, LawfulMonad.bind_assoc]
      refine Eq.trans ?_ (congrArg (· >>= _) (via_bind ..).symm)
      erw [LawfulMonad.bind_assoc]
      refine congrArg _ (funext fun r => ?_)
      erw [pure_bind, serve_map, left_ideal, via_map, bind_map_left, Functor.map_map, Functor.map_map]
      rfl
    · erw [if_neg e, if_neg (mt j.1 e)]; rfl
  · rfl
  · exact p.elim
theorem ideal_run (A : w.Player R n Prop) : ((w.blind B c).game μ).run A () = (B.game μ).run ((w.relay n false id).run A) () := by
  rw [game_run, game_run]
  refine (aside_rename (e := Prod.map id w.inp) (injective_id.prodMap hw.inp) (ν' := nu B μ) (fun _ => rfl) (fun _ => rfl) _).symm.trans
    (congrArg _ ?_)
  erw [via_bind, up_rename]
  refine ((congrArg (· >>= _) (via_map ..)).trans (bind_map_left ..)).trans (congrArg _ (funext fun y => ?_))
  erw [via_map, via_serve, relay_run, id_map, serve_via]
  exact (congrArg _ (serve_abs _ (ideal_step hw B c μ) _ y)).symm.trans (Functor.map_map ..)
variable {c} {g : (z : Q) → R z}
theorem carries (h : w.Fits c g) : w.Carries c (.fixed g) := by
  have k : ∀ y, fixed g (call y) = .pure (g y) := fun _ => rfl
  refine ⟨fun _ _ => wrong_le hw h (fun _ _ => rfl) rfl, fun _ => exceeds_le hw h rfl, fun T _ => hits_le hw h T rfl,
    fun n => ⟨fun b => ⟨fun A => ?_, fun A => ?_, fun A => ?_, fun A => ?_⟩, fun B μ A => by rw [ideal_run hw]⟩⟩
  · simpa only [via_lift] using gaps_le b hw h k A
  · simpa only [via_lift] using forges_le b hw h k A
  · simpa only [via_lift] using frames_le b hw h k A
  · simpa only [via_lift] using real_eq b hw h k A
omit hw
theorem pass_calls {b} {o : Q ⊕ (M.system n b).Ask → Bool} {k : ℕ} (h : ∀ l x m π, (w.write l x m π).Calls (fun z => o (.inl z)) k)
    {j} (h' : ∀ c, (o (.inr c)).toNat ≤ j) (c) : (w.pass n b (.inr c)).Calls o (j + k) := by
  rcases c with e | (⟨i, l, x, m, a⟩ | i) | p
  · exact (Prog.Calls.call _).mono ((h' _).trans (by omega))
  · refine ((Prog.Calls.call _).mono (h' _)).bind fun r => ?_
    rcases r with _ | ⟨_ | π, z⟩
    · trivial
    · trivial
    · exact Prog.Calls.map ((Prog.Calls.via (k := 1) (o := fun z => o (.inl z)) (fun z => by simpa using .call _) (h ..)).mono (one_mul k).le)
  · exact ((Prog.Calls.call _).mono ((h' _).trans (by omega))).map
  · exact p.elim
theorem lifts {k : ℕ} (h : ∀ l x m π, (w.write l x m π).Calls (fun _ => true) k) : w.Lifts k := fun α β n b f N A s => by
  rw [show k * N = 0 + k * N + 0 by omega]
  refine lifted_of_calls (c := w.relay n b f) (fun x s h => ?_) (fun _ => trivial) (fun x s j => ?_) (fun _ _ => trivial) s
  · rcases x with x | _
    exacts [⟨call (R := Two R (M.system n b).Reply) (.inl x), plain_call rfl le_rfl, rfl⟩, (nomatch h)]
  · rcases x with x | x
    · exact absurd rfl j
    · exact ((pass_calls (o := Sum.isLeft) (j := 0) h (fun _ => le_rfl) x).mono (zero_add k).le).map.law
end Wire
end VrfRefine.AsconRing
