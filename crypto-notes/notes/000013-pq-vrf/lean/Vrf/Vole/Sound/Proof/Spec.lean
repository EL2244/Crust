import Vrf.Vole.Sound.Proof.Ends
import Vrf.Nizk.Proof.Counts
/-! # What soundness needs of a system: its verifier, and where its simulator programs -/
noncomputable section
namespace Vrf.Vole.Sound
open Classical Common Gadget Shape Rounds Function Nizk
section All
variable {Z ι β : Type} {V : Z → Type} {T : Table V}
theorem can_allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} {v} (h : Can T (allD f) v) (i) : Can T (f i) (v i) := by
  obtain ⟨v, h', rfl⟩ := can_map.1 h
  have key : ∀ (l : List ι) v, Can T (allD.go f l) v → ∀ i m, Can T (f i) (v i m) := fun l => by
    induction l with
    | nil => intro _ _ _ m; cases m
    | cons a l ih =>
      intro v h i m
      simp only [allD.go, can_bind, can_pure] at h
      obtain ⟨x, hx, w, hw, rfl⟩ := h
      by_cases e : i = a
      · subst e; simpa using hx
      · simpa [e] using ih w hw i _
  exact key _ _ h' i _
end All
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {μ : Ending X} {κ : Kit R X μ} {T : Tb R X}
  {Tr : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e : X.Tops ≃ Tr.Tops} {co : Coins X.Key X.Sent}
  {ε : ℝ} {D : R.Doom ε} {St W K : Type}
local notation "O" => hashed Tr e (Ending.chain R μ) κ.sa co
/-- The opened leaves are in the table, and the tags follow from them. -/
theorem can_recover {C : X.Chain R} {σ π f q} (h : Can T ((hashed Tr e C κ.sa co).recover σ π) (some (f, q))) {g} (x : Extends g T) :
    ∃ (s : S.Leaves S.Seed) (t : S.Tapes),
    (∀ i j, j ≠ part π.later.c i → T (.leaf σ i j (s i j)) = some (t i j) ∧ (t i j).1 = f.1 i j) ∧
    let r := corrected (rows s t π.later.c) f.2.1 π.later.c
    q = tags r fun k => g (.label σ (X.tag f.1) k (label r k)) + form k π.later.c • f.2.2 k := by
  obtain ⟨o, -, h⟩ := can_bind.1 h
  rcases o with _ | s
  · cases h
  obtain ⟨t, a, h⟩ := can_bind.1 h
  obtain ⟨z, b, h⟩ := can_bind.1 h
  have b' := b.val (noDraw_all fun k => noDraw_call (V := Pt.Ans) (Pt.label σ _ k _)) x
  rw [val_all] at b'
  cases h; subst b'
  refine ⟨s, fun i j => t ⟨i, j⟩, fun i j n => ⟨?_, rfl⟩, rfl⟩
  have := can_allD a ⟨i, j⟩
  rw [if_neg n] at this; exact can_call.1 this

variable (κ Tr e co) (U : Outer R St W K)
structure Spec (N : System U.rel (Pt.Ans (R := R) (X := X)) (Proof (hashed Tr e (Ending.chain R μ) κ.sa co)) K) : Prop where
  verify : ∀ s π, N.verify s π = if U.fits s π.later.m1 then μ.verify (hashed Tr e (Ending.chain R μ) κ.sa co) (U.st s) π else pure false
  same : ∀ s s' a, U.st s = U.st s' → U.fits s a → U.fits s' a → N.same s s'
  sim : ∀ u T s r z, Can T (N.simulate s u) r → N.set r.2 z ≠ none → N.set u z ≠ none ∨
    ∃ h i a, (z = .grind h i ∨ z = .delta h i) ∧ U.fits s a ∧ κ.Tip T (U.st s) a h
variable {κ Tr e co U}
/-- The simulator of an ending, which finds its counter in any way. -/
abbrev finder (n : (Ending.chain R μ).counters = X.counters) (sh : S.Chal → Prop) (op : S.Chal → PMF Tr.Open) (pa : X.Salt → Tr.Open → S.Chal → Pt R X → List (Bits S.Label))
    (fo : (Fin X.counters → Fin X.den × S.Chal) → Option (Fin X.counters × S.Chal)) : Faker (O) :=
  { hashedFaker (C := Ending.chain R μ) id n sh op pa with found := fo }
theorem spec_at (ca : U.Carries) {n sh op pa fo once t} : Spec κ Tr e co U (μ.system (O) (finder n sh op pa fo) U once t) where
  verify _ _ := rfl
  same s s' a h b c := .inr ⟨h, .inr ⟨a, b, c⟩⟩
  sim u T s r z c h := by
    simp only [Ending.system, Ops.system] at c h ⊢
    split at c
    · cases c; exact .inl h
    obtain ⟨y, hy, c⟩ := can_bind.1 c
    obtain ⟨m, c', rfl⟩ := can_bind.1 c
    replace hy := can_sample.1 hy
    refine or_iff_not_imp_left.2 fun o => ?_
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 fun k => h (List.findSome?_eq_none_iff.2 fun x hx =>
      (List.mem_cons.1 hx).elim (fun e => e ▸ k) (List.findSome?_eq_none_iff.1 (not_not.1 o) x))
    obtain ⟨m', rfl, hw⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨p, k, tip⟩ := fake_tip c'
    cases z with
    | grind h' i =>
      obtain rfl : h' = m'.h := by_contra fun e => by cases (if_neg e).symm.trans hw
      exact ⟨_, _, _, .inl rfl, ca.2 s y hy p k, tip⟩
    | delta h' i =>
      obtain rfl : h' = m'.h := by_contra fun e => by cases (if_neg e).symm.trans hw
      exact ⟨_, _, _, .inr rfl, ca.2 s y hy p k, tip⟩
    | _ => cases hw
theorem spec_system {κ : Kit R X} (ca : U.Carries) {n sh op pa once t} :
    Spec κ Tr e co U ((hashed Tr e (digests R X) κ.sa co).system (hashedFaker id n sh op pa) U once t) := spec_at (n := n) (sh := sh) ca
variable {N : System U.rel (Pt.Ans (R := R) (X := X)) (Proof (hashed Tr e (Ending.chain R μ) κ.sa co)) K}
/-- Each programmed point ends the chain of a simulated statement. -/
def Tips (κ : Kit R X μ) (U : Outer R St W K) {P} (N : System U.rel (Pt.Ans (R := R) (X := X)) P K) (u : N.σ) (l : List St) (T : Tb R X) : Prop :=
  ∀ z, N.set u z ≠ none → ∃ h i a, ∃ s ∈ l, (z = .grind h i ∨ z = .delta h i) ∧ U.fits s a ∧ κ.Tip T (U.st s) a h
namespace Spec
variable (sp : Spec κ Tr e co U N)
include sp
theorem checked (pl : Plain Tr) (n : κ.Named) {L s π} (c : Checked (κ.game D) N (Tips κ U N) L T s π) :
    U.fits s π.later.m1 ∧ look (table L) (μ.verify (O) (U.st s) π) = some true := by
  obtain ⟨u, l, i, new, r⟩ := c.run
  rw [sp.verify] at r
  split at r
  swap
  · cases r
  refine ⟨‹_›, apart pl n c.clear c.tied.grows (set := N.set u) (fun z hz => ?_) r⟩
  obtain ⟨h, k, a, s', m, p, f, t⟩ := i z hz
  exact ⟨h, k, _, a, p, t, fun ⟨x, y⟩ => new s' m (sp.same s' s a x f (y ▸ ‹_›))⟩
theorem traced {t np nv ns} (law : N.Lawful t np nv ns) {Q Q' : Log _ → Tb R X → Prop}
    (keep : ∀ L L' T T', Grows (table L) (table L') → Grows T T' → (Q L T → Q L' T') ∧ (Q' L T → Q' L' T'))
    (lied : ∀ L T s π, Checked (κ.game D) N (Tips κ U N) L T s π → (¬ ∃ w, U.rel s w) → Q L T)
    (failed : ∀ L T s π, Checked (κ.game D) N (Tips κ U N) L T s π → (¬ ∃ w ∈ N.extract L s π, U.rel s w) → Q' L T) :
    Traced (κ.game D) N (Tips κ U N) Q Q' where
  plain := law.plain
  start z h := (h (law.start z)).elim
  grow u l T T' i g z hz := let ⟨h, k, a, s, m, p, f, t⟩ := i z hz; ⟨h, k, a, s, m, p, f, t.mono g⟩
  sim u l T s r i c z hz := by
    rcases sp.sim u T s r z c hz with o | ⟨h, k, a, p, f, t⟩
    · obtain ⟨h, k, a, s, m, p⟩ := i z o; exact ⟨h, k, a, s, .tail _ m, p⟩
    · exact ⟨h, k, a, s, .head _, p, f, t⟩
  keep := keep
  lied := lied
  failed := failed
end Spec
theorem Kit.Fine.marked {n δ γ : ℝ} (k : κ.Fine n δ γ) (sh : Shares) (hγ : 0 ≤ γ) (he : 0 ≤ roundErr S X.sizes n ε) (hδ : 0 ≤ δ)
    {G α : Type} {RG : G → Type} {E : Env G RG} {p : World RG _ α} {q q' : ℕ} (hp : Law.Calls Sum.isRight p q)
    (hp' : Law.Calls (Sum.elim (fun _ => false) isChal) p q') :
    chance ((κ.game D).run Pt.law E p) (·.2.2) ≤ q' * roundErr S X.sizes n ε + bound δ γ 1 2 q :=
  lucky_marked (k.ok sh hγ he) he hδ hγ (fun T z o rd c nw hz => (k.rare_at sh c he z rd nw hz).trans_eq (by simp [o])) hp hp'
/-! ## The calls for challenges -/
theorem rounds_chal (k a h l) : ((digests R X).rounds k a h l).Calls isChal (2 * k) := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact (Prog.Calls.call_one _).bind_le (fun _ => (Prog.Calls.call_one _).bind fun _ => ih ..) (by omega)
theorem salt_chal {C : X.Chain R} (s r) : ((hashed Tr e C κ.sa co).salt s r).Calls isChal 0 := by
  simp only [hashed]; split
  exacts [.call_zero rfl 0, trivial, trivial]
theorem verify_chal (pl : Plain Tr) (s π) : (μ.verify (O) s π).Calls isChal (2 * R.more + 6) := by
  rw [μ.verify_eq]
  refine (salt_chal ..).bind_le (b := 0 + (2 * R.more + 6)) (fun σ => (recover_only pl (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) π).bind fun y => ?_) (by omega)
  rcases y with _ | ⟨f, q⟩
  · trivial
  exact Prog.Calls.bind_le (b := 2) ((Prog.Calls.call_zero rfl 0).bind fun _ => (Prog.Calls.call_one _).bind fun _ =>
    (Prog.Calls.call_one _).bind fun _ => Prog.Calls.bind (μ.rounds_eq .. ▸ rounds_chal ..) fun _ => (μ.calls_chi _).bind fun _ =>
    μ.calls_third ..) (fun h => (μ.calls_last ..).map) (by omega)
theorem fake_chal (pl : Plain Tr) {n sh op pa fo} (x) : ((O).fake (finder n sh op pa fo) x).Calls isChal (2 * R.more + 4) := by
  obtain ⟨s, m0, tell⟩ := x
  refine Prog.Calls.bind_le (a := 0) (b := 0 + (2 * R.more + 4)) (by cases co; exacts [trivial, trivial, fun _ => trivial])
    (fun _ => (salt_chal ..).bind fun σ => .sample_bind fun plan => ?_) (by omega)
  split
  swap
  · trivial
  iterate 7 refine .sample_bind fun _ => ?_
  refine (recover_only pl (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) _).bind_le (b := 2 * R.more + 4) (fun y => ?_) (by omega)
  rcases y with _ | ⟨f, q⟩
  · trivial
  refine (Prog.Calls.call_zero rfl 0).bind_le (fun _ => (Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind fun _ =>
    Prog.Calls.bind (μ.rounds_eq .. ▸ rounds_chal ..) fun _ => (μ.calls_chi _).bind fun _ => (μ.calls_third ..).bind fun _ =>
    Prog.Calls.bind (a := 0) (b := 0) (zero_bind ((pl _ _ _).2 _ fun _ _ => rfl) fun s => ?_) fun _ => trivial) (by omega)
  rcases s with _ | s
  · trivial
  refine zero_bind ((calls_allD (a := 0) fun x => ?_).mono (by simp)) fun _ => trivial
  split
  exacts [trivial, .call_zero rfl 0]
theorem chal_at (pl : Plain Tr) {n sh op pa fo once t} : let N := μ.system (O) (finder n sh op pa fo) U once t
    (∀ s u, Law.Calls isChal (N.simulate s u) (2 * R.more + 4)) ∧ ∀ s π, Law.Calls isChal (N.verify s π) (2 * R.more + 6) := by
  refine ⟨fun s u => Prog.Calls.law ?_, fun s π => Prog.Calls.law ?_⟩ <;> simp only [Ending.system, Ops.system] <;> split
  exacts [trivial, .sample_bind fun _ => (fake_chal pl _).bind (b := 0) fun _ => trivial, verify_chal pl .., trivial]
theorem system_chal {κ : Kit R X} (pl : Plain Tr) {n sh op pa once t} :
    let N := (hashed Tr e (digests R X) κ.sa co).system (hashedFaker id n sh op pa) U once t
    (∀ s u, Law.Calls isChal (N.simulate s u) (2 * R.more + 4)) ∧ ∀ s π, Law.Calls isChal (N.verify s π) (2 * R.more + 6) :=
  chal_at (κ := κ) (n := n) (sh := sh) pl
theorem roundErr_nonneg (S : Shape) (z : Sizes) (n ε : ℝ) : 0 ≤ roundErr S z n ε :=
  le_max_of_le_right (le_max_of_le_left (by positivity))
theorem named_of {M : ℝ} (h : X.binds ∨ κ.sa.Room M) (hs : M ≤ Fintype.card X.Salt → κ.hs) : κ.Named := by
  refine h.imp_right fun r => ?_
  unfold Salting.Room at r
  split <;> simp_all
end Vrf.Vole.Sound
