import Vrf.Symmetric.AnyKey.Proof.Forms
import Vrf.Symmetric.AnyKey.Proof.Correct
import Vrf.Symmetric.Ascon.Main
import Vrf.Symmetric.Keys.Main
/-! # The Ascon VRF with hashed trees -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Vole Qrom Effort Fintype
open Common hiding beside right
open Quantum (Tabled)
open Nizk (World own)
variable {In Z Z' G Ω P K : Type} {V : Z → Type} {V' : Z' → Type} {RG : G → Type}

/-- The binding of the key, in a world that holds the key's oracles beside others. -/
theorem twice_le {X : Keys.Expand T V'} {τ : PMF Ω} {tab ε} (H : X.Binds τ tab ε) {c : (z : Z') → Prog Z V (V' z)}
    (he : ∀ z, NoDraw (c z)) (h₁ : ∀ d, NoDraw (X.x₁ d)) (h₂ : ∀ d, NoDraw (X.x₂ d))
    {E : Env _ (Two (Ans X In) V)} {F : Env G RG} (hF : Tabled F all) {k}
    (u : Via E (beside (beside (.random (law X In)) (table τ tab)) F) k) (hk : ∀ x, Reads all all (k x) 1)
    (l : ∀ z, k (.inl z) = call (R := Two (Two (Ans X In) V') RG) (.inl (.inl z)))
    (r : ∀ z, (Core.right (c z)).via k = call (R := Two (Two (Ans X In) V') RG) (.inl (.inr z)))
    {α : Type} (key : α → PK) (test : α → _ → Prop) (ht : ∀ a d, test a d → Keys.Twice (T.Opens d (key a))) (e : Effort) (m)
    (A : Unit → World (Ans X In) V (List α)) (f : e.Fits all (A ())) (s : Short m A) :
    E.Pr (do anyOf (← A ()) fun a => test a <$> run c (X.read _ (key a))) ≤ e.work (2 * m) * ε := by
  refine u.le hF fun g => ?_
  have rd (pk : PK) : (run (In := In) c (X.read _ pk)).via (down k g) = X.read _ pk := by
    rw [run, via_via]
    refine (congrArg (Prog.via · _) (funext fun z => ?_)).trans (via_self _)
    rw [← via_down]
    rcases z with z | z
    · dsimp only; rw [left, via_call, via_call, l, via_call]; exact via_call ..
    · dsimp only; rw [r, via_call]; exact via_call ..
  have := H _ _ (fun _ => unif Block) (List.map key <$> (A ()).via (down k g)) m 1 e.q e.d e.h
    (counted_mark (fun _ _ => rfl) (((has_of_fits f).via fun _ => reads_down (hk _) g).map _).counted)
  rw [Nat.cast_one, one_mul, ← work_eq, bind_map_left] at this
  refine le_trans ?_ this
  rw [via_bind, Nizk.bind_congr_leaves (Nizk.leaves_via s _) (g := fun l => (anyOf (l.take m) fun a =>
    test a <$> run c (X.read _ (key a))).via (down k g)) fun l h => by rw [List.take_of_length_le h]]
  have n (pk : PK) : NoDraw (X.read (fun _ : PK × In => Block) pk) :=
    rd pk ▸ Hop.noDraw_via (plain_read X In he h₁ h₂ pk) fun x => (reads_down (hk x) g).noDraw
  refine Normal.pr_mono (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _) (Proof.whole_table ..)) _) fun t =>
    Normal.true_le (Math.fixed_seq ..) (Math.fixed_seq ..) fun l => ?_
  simp only [via_anyOf, via_map, rd, ← List.map_take]
  rw [fixed_true _ (noDraw_anyOf (fun _ => noDraw_map _ (n _)) _), fixed_true _ (noDraw_anyOf (f := X.twice _) (fun _ => noDraw_map _ (n _)) _),
    val_anyOf, val_anyOf]
  refine ind_mono fun ⟨a, m, h⟩ => ⟨_, List.mem_map_of_mem m, ?_⟩
  rw [val_map] at h
  rw [Keys.Expand.twice, val_map]
  exact ht _ _ h
theorem ambiguous_le {X : Keys.Expand T V'} {τ : PMF Ω} {tab ε} (H : X.Binds τ tab ε) {c : (z : Z') → Prog Z V (V' z)} (he h₁ h₂)
    {E : Env _ (Two (Ans X In) V)} {F : Env G RG} (hF : Tabled F all) {k}
    (u : Via E (beside (beside (.random (law X In)) (table τ tab)) F) k) (hk : ∀ x, Reads all all (k x) 1)
    (l : ∀ z, k (.inl z) = call (R := Two (Two (Ans X In) V') RG) (.inl (.inl z)))
    (r : ∀ z, (Core.right (c z)).via k = call (R := Two (Two (Ans X In) V') RG) (.inl (.inr z)))
    {rel : St In → Bits Wit → Prop} (Γ : Nizk.System rel V P (Bits (Fin 128))) (e : Effort) (m A) (f : e.Fits all (A ())) (s : Short m A) :
    (frame X In c he h₁ h₂).ambiguous Γ E A ≤ e.work (2 * m) * ε :=
  twice_le H he h₁ h₂ hF u hk l r Prod.fst _ (fun _ _ ⟨k, k', ne, o⟩ => ⟨k, k', fun e => ne (congrArg _ e), o⟩) e m A f s
theorem rom_eq (E : Env G RG) (ν : (z : Z) → PMF (V z)) : Nizk.rom E ν = beside E (.random ν) := by
  have : E.start.map (·, fun _ => none) = (beside E (.random ν)).start :=
    congrArg E.start.bind (funext fun _ => (PMF.pure_map ..).symm)
  exact (congrArg (Env.mk _ _) (rom_answer ..)).trans (congrArg (Env.mk _ · _) this)
/-- No further oracle. -/
abbrev nothing : Env Empty fun _ => Unit := table (.pure ()) fun _ _ => ()
theorem tabled_keys (X : Keys.Expand T V') : Tabled (.random (law X In)) all := Quantum.Lifting.tabled_random ..

section Hashed
variable (In) {ν : (z : Z) → PMF (V z)}
/-- With matrices straight from the hashes, all that is read comes from the key's side. -/
def read₀ (pk : PK) : Prog _ (Ans direct In) (Block × Mat × Mat) := do
  let c ← call (R := Ans direct In) (.inl (.point pk.1)); let d₁ ← call (R := Ans direct In) (.inl (.first pk.1))
  pure (c, d₁, ← call (R := Ans direct In) (.inl (.second pk.1 pk.2.1)))
theorem read_eq (pk) : (hashFrame In V).read pk = left (read₀ In pk) := rfl
theorem stmt_free (pk x y) : Law.Calls Sum.isRight ((hashFrame In V).stmt pk x y) 0 :=
  lawCalls_bind (a := 0) (b := 0) (calls_left_right (read₀ In pk)) fun _ => lawCalls_bind (a := 0) (b := 0) (calls_left_right _) fun _ =>
    lawCalls_bind (a := 0) (b := 0) (calls_left_right _) fun _ => trivial
theorem anyKey_hashed {rel : St In → Bits Wit → Prop} (Γ : Nizk.System rel V P (Bits (Fin 128)))
    (hf : (hashFrame In V).Forces rel) {n} (hv : ∀ s π, Brief (Γ.verify s π) n) {s : Effort → ℝ} (s0 : ∀ e, 0 ≤ s e)
    (hs : ∀ (e : Effort) B, e.Has all Sum.isRight B → Γ.sound (beside (.random (law direct In)) (.random ν)) (B >>= (hashFrame In V).told Γ) ≤ s e)
    {b : Effort → ℕ → ℝ} (hb : ∀ e m, s (e.add (m * n)) + e.work (2 * m) / 2 ^ 141 ≤ b e m) :
    AnyKey ((hashFrame In V).scheme Γ Cipher.Dg).toVerifier (withOuter In (Nizk.rom (.random (law direct In)) ν))
      ((hashFrame In V).truth.hashed _) (unif Cipher.Dg) b := by
  rw [rom_eq]
  have hE := Normal.tabled_beside (tabled_keys (In := In) direct) ν
  refine anyKey_of_firm hE (fun e m A u l => le_trans ?_ (hb e m)) _
  refine ((hashFrame In V).firm Γ hE hf (fun s π => (hv s π).1) (stmt_free In) (fun s π => calls_own (hv s π)) s0 hs
    (fun e m A => ambiguous_le (Keys.theoremA.2 _ _ _ _ (.pure ()) fun _ _ => ()) _ _ _ (Quantum.Lifting.tabled_random ..)
      (Via.left.onLeft _) (fun | .inl _ | .inr _ => reads_call rfl le_rfl) (fun _ => rfl) (·.elim) Γ e m A) e m A u l).trans_eq ?_
  simp only [zero_add, mul_one_div]
end Hashed
theorem told_free {rel : St In → Bits Wit → Prop} (Γ : Nizk.System rel V P (Bits (Fin 128))) {e : Effort} {B} (u : e.Has all Sum.isRight B) :
    e.Has all Sum.isRight (B >>= (hashFrame In V).told Γ) :=
  e.add_zero ▸ u.bind (f := (hashFrame In V).told Γ) fun _ => lawCalls_bind (b := 0) (stmt_free In ..) fun _ => by trivial
theorem small_run (L : LeanForm) (e) : (L.running e).Small := small_running e L.small
theorem boundTwo_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ boundTwo x := by unfold boundTwo; positivity
theorem chainBound_nonneg {W ε M : ℝ} {J} (h : 0 ≤ W) (hM : 0 ≤ M) : 0 ≤ Select.chainBound W ε M J := by unfold Select.chainBound; positivity
theorem hashedAnyKey : HashedAnyKey := by
  intro In G c b s co F hP hG hy E T
  obtain ⟨flat, gr, bo, -⟩ := constraints In G.K
  have fo := (framed In _ _ (Pt.Ans (R := F.R) (X := leanSpace G (Fin 128) (Fin 712) Empty (Bits (Fin c)) 8 4 s)) _ direct (·.elim) (·.elim)
    (fun _ => trivial) (fun _ => trivial) G (Bits (Fin c)) ((), fun _ _ => ())).1
  refine ⟨fun hs name hn => ?_, fun e => ?_⟩
  · have sound := lean_sound F hP hG hy (card_fin _) gr flat bo ((), fun _ _ => ()) (tabled_keys (In := In) direct) (.inr (room_cast hs))
    refine anyKey_hashed In _ fo (fun _ _ => brief_verify (small_naming F.small name) ..) (fun e => ?_) (fun e B u => ?_)
      (s := leanErr (nv F.S F.R)) fun e m => le_of_eq ?_
    · cases e
      exacts [boundTwo_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), add_nonneg (div_nonneg (work_nonneg _) (pow_nonneg zero_le_two _))
        (chainBound_nonneg (work_nonneg _) (pow_nonneg zero_le_two _))]
    · rcases hn with rfl | rfl
      · exact (hashFrame In _).sound_renamed (hashSystem F ((), fun _ _ => ()) Stmt.name) (read := read₀ In) (fun _ _ _ _ => trivial)
          (hashedSubjects (S := F.S) (R := F.R) (X := leanSpace F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z)) (tabled_keys direct) hashedSubjects_law
          (read_eq In) (F.system (.fixed (S := F.S) F.R ((), fun _ _ => ()))) (recast (n' := id)) (lean_renames F rfl _ Stmt.name) (sound e) u
      · exact sound e _ (told_free _ u)
    · cases e <;> simp only [hashedErr, leanErr, add, Effort.work, add_mul, one_mul, add_assoc, Nat.cast_add]
  · refine anyKey_hashed In _ fo (fun _ _ => brief_verify (small_run F e) ..) (s := fun e => e.work (2 * nv F.S F.R) / 2 ^ 128)
      (fun _ => div_nonneg (work_nonneg _) (by positivity)) (fun e' B u => running_sound F hP hG hy (card_fin _) gr flat bo _
        (tabled_keys direct) e _ _ _ e' _ (told_free _ u))
      fun e m => le_of_eq ?_
    cases e <;> simp only [hashedErr, add, Effort.work, add_mul, add_assoc, Nat.cast_add]
theorem hashedCorrect : HashedCorrect := fun In G c s co name hG => by
  let F := lean In G c s co 0
  have gr := (constraints In G.K).2.1
  have hT : F.ops.T.Correct fun _ => True := leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split; exacts [noDraw_call _, trivial]
  have hO : (naming (S := F.S) F.ops name).Plain := plain_naming (hashed_plain (Space.Chain.Known.facts (.inl rfl)).1) _
  obtain ⟨hv, hA⟩ := fixed_accepts (O := naming (S := F.S) F.ops name) hT hO hG gr ((), fun _ _ => ()) (Faker.naming F.faker name) co.once 0
  unfold hashWorld; rw [rom_eq]
  refine (hashFrame In _).correct _ (Normal.tabled_beside (tabled_keys direct) _)
    ((framed In _ _ _ _ direct _ _ _ _ G (Bits (Fin c)) _).2.2 _ _ _ _).1 hv hA (fun B => ?_) _
  let X := leanSpace G (Fin 128) (Fin 712) Empty (Bits (Fin c)) 8 4 s
  let bad := fun h => allOf (miss F.R (X := X) (fun _ => True) h) (List.finRange _)
  have p0 : 0 ≤ 1 - valid G s fun _ => True := invalid_nonneg (X := X) _
  obtain ⟨fl, -, bo, -⟩ := constraints In G.K
  obtain ⟨-, -, ca, ho, -⟩ := flatSound F.S F.R fl ((), fun _ _ => ()) bo
  let : Fintype (naming (S := F.S) F.ops name).C.D := s.finD
  refine incomplete_all (O := naming (S := F.S) F.ops name) hT hO hG gr ho ca (.random _) (Φ := fun h => odds Pt.law (bad h))
    (fun h z u => (odds_step ..).le) (fun h u st => odds_one _ (noDraw_allOf (fun i => noDraw_map _ (noDraw_lastCall _ _)) _) fun g e =>
      (val_allOf ..).2 fun i _ => (val_map ..).mpr (st g e i)) (pow_nonneg p0 _) (fun (h : X.D) => (mean_pure ..).le.trans ?_) _ _ _ _ B
  show Vole.odds Pt.law (bad h) (fun _ => none) ≤ _
  rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial])) (List.nodup_finRange _)]
  rw [ENNReal.ofReal_pow p0]
  simp only [odds_miss, List.map_const', List.prod_replicate, List.length_finRange]
  rfl
end Vrf.Symmetric.AsconVrf
