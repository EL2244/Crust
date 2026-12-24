import Vrf.Transparency.Cipher.Proof.Counts
import Vrf.Transparency.Cipher.Proof.Tables
import Vrf.Transparency.Cipher.Proof.Once
import Vrf.Vole.QuantumHide.Cipher
/-! Hiding on the cipher, from `Vole.SentHides`. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Common.Subgaussian Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Function
open Common.Prog (Same)
namespace Ctr
section Worlds
variable {G A C Z α : Type} {RG : G → Type} {VA : A → Type} {VC : C → Type} {V : Z → Type}
def spread : (c : G ⊕ C ⊕ Z) → World (Two RG (Two VA VC)) V (Two RG (Two VC V) c)
  | .inl g => call (R := Two (Two RG (Two VA VC)) V) (.inl (.inl g))
  | .inr (.inl c) => call (R := Two (Two RG (Two VA VC)) V) (.inl (.inr (.inr c)))
  | .inr (.inr z) => call (R := Two (Two RG (Two VA VC)) V) (.inr z)
/-- Oracles that are not called may be left out, and the others regrouped. -/
theorem law_spread (E : Env G RG) (X : Env A VA) (Y : Env C VC) (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ C ⊕ Z) (Two RG (Two VC V)) α) :
    (rom (Core.beside E (Core.beside X Y)) ν).law (p.via spread) = (Core.beside E (Core.beside Y (.random ν))).law p := ext_mean fun φ => by
  rw [Env.mean_law, Env.mean_law]
  conv => enter [1, 1]; simp only [rom, Core.beside, Env.random]
  conv => enter [2, 1]; simp only [Core.beside, Env.random]
  erw [mean_map, mean_bind, mean_bind]
  simp only [PMF.pure_map, mean_map]
  conv => enter [1, 2, s]; erw [mean_bind]; simp only [mean_map]
  conv => enter [2, 2, s]; erw [mean_map, mean_bind]; simp only [mean_pure]
  refine congrArg _ (funext fun s => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun y => (congrArg _ (funext fun x => ?_)).trans (mean_const ..))
  have := lawWith_abs (h := fun c u => lawWith (rom (Core.beside E (Core.beside X Y)) ν).answer (spread c) u)
    (fun u => (u.1.1, u.1.2.2, u.2)) (h' := (Core.beside E (Core.beside Y (.random ν))).answer) (fun c u => by
      rcases c with c | c | c <;> refine (congrArg _ (lawWith_call ..)).trans ?_ <;> simp only [rom, Core.beside, PMF.map_comp] <;> rfl) p ((s, x, y), fun _ => none)
  erw [lawWith_via]
  exact .trans (mean_map _ (fun r : α × _ => (r.1, r.2.1.1, r.2.1.2.2, r.2.2)) fun r => φ r.1).symm (congrArg (mean · _) this)
end Worlds
theorem via_eq {Q Q' α : Type} {A : Q → Type} {A' : Q' → Type} (p : Prog Q A α) (f : (x : Q) → Prog Q' A' (A x)) :
    p.via f = Prod.fst <$> p.serve (fun x (u : Unit) => (·, u) <$> f x) () := by rw [serve_still, Functor.map_map]; exact (id_map _).symm
section Any
variable (F : Ciphered) (sh : F.z.Salt → F.A × F.B) {G W P α : Type} {RG : G → Type} {rel : F.R.St → W → Prop}
abbrev Cp := (F.Seed × F.A) × Bool × F.Seed
abbrev Both := Two (fun _ : Cp F => F.Seed) F.Ans
def encAt (σ : F.z.Salt) (s : F.Seed) (x : F.P × Bool ⊕ F.Leaf × Fin F.nb) : Prog _ (Both F) F.Seed :=
  call (R := Both F) (.inl ((s, (sh σ).1), true, F.blk ((sh σ).2, F.ctr x)))
def growAt : (c : F.Pts) → Prog _ (Both F) c.Ans
  | .node σ p s => do pure (← encAt F sh σ s (.inl (p, false)), ← encAt F sh σ s (.inl (p, true)))
  | .leaf σ i j s => F.cut i <$> Vole.all fun n => encAt F sh σ s (.inr (⟨i, j⟩, n))
  | c => call (R := Both F) (.inr c)
def treeAt : F.Pts → Bool | .node .. | .leaf .. => true | _ => false
abbrev mask (g : (c : F.Pts) → c.Ans) (c : F.Pts) : Prog _ F.Ans c.Ans :=
  @ite _ (c ∈ {c | treeAt F c = false}) (propDecidable _) (call c) (pure (g c))
theorem mask_on {g c} (h : treeAt F c) : mask F g c = pure (g c) := if_neg (by simp [h])
theorem mask_off {g c} (h : ¬ treeAt F c) : mask F g c = call c := if_pos (by simpa using h)
theorem grow_mask (g c) : (growAt F sh c).via (onRight (mask F g)) = growAt F sh c := by
  cases c with
  | node => rfl
  | leaf => simp only [growAt, via_map, Vole.all, via_each]; rfl
  | _ => simp only [growAt, via_call, onRight]; erw [mask, if_pos rfl]; rfl
/-- The player of `Vole.SentHides` holds the unused points itself. -/
def inward (g : (c : F.Pts) → c.Ans) : (c : Ask G (Cp F ⊕ F.Pts) F.R.St Unit) →
    Asker RG (Two F.Ans F.MoreAns) F.R.St Unit P (c.Reply RG (Both F) P)
  | .other x => call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.other x)
  | .hash (.inl c) => call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.hash (Sum.inr (Sum.inr c)))
  | .hash (.inr c) => if treeAt F c then pure (g c) else call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.hash (Sum.inl c))
  | .prove s u => call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.prove s u)
/-- The same calls after `split`. -/
def onward (g : (c : F.Pts) → c.Ans) : (c : Ask G (Cp F ⊕ F.Pts) F.R.St Unit) →
    Asker (Two RG F.MoreAns) F.Ans F.R.St Unit P (c.Reply RG (Both F) P)
  | .other x => call (R := Ask.Reply (Two RG F.MoreAns) F.Ans _) (.other (.inl x))
  | .hash (.inl c) => call (R := Ask.Reply (Two RG F.MoreAns) F.Ans _) (.other (.inr (.inr c)))
  | .hash (.inr c) => if treeAt F c then pure (g c) else call (R := Ask.Reply (Two RG F.MoreAns) F.Ans _) (.hash c)
  | .prove s u => call (R := Ask.Reply (Two RG F.MoreAns) F.Ans _) (.prove s u)
theorem inward_split (g) (p : Asker RG (Both F) F.R.St Unit P α) : (p.via (inward F g)).via F.split = p.via (onward F g) := by
  rw [via_via]
  refine congrArg (Prog.via · p) (funext fun c => ?_)
  rcases c with x | (c | c) | s
  any_goals rfl
  cases c <;> rfl
theorem route_off {c} (h : ¬ treeAt F c) : F.route (RG := RG) (.inr c) = call (R := Two (Two RG F.MoreAns) F.Ans) (.inr c) := by
  cases c <;> first | rfl | exact (h rfl).elim
variable {F sh} (hs : ∀ σ, F.short (RG := RG) σ = pure (sh σ))
include hs
theorem route_eq (c : F.Pts) : F.route (RG := RG) (.inr c) = (own (growAt F sh c)).via spread := by
  cases c with
  | node σ p s => simp only [CipherTree.route, CipherTree.enc, hs, pure_bind]; rfl
  | leaf σ i j s => simp only [CipherTree.route, CipherTree.enc, hs, pure_bind, growAt, own, via_map, Vole.all, via_each]; rfl
  | _ => rfl
theorem own_route (p : Prog _ F.Ans α) : (own p).via (F.route (RG := RG)) = (own (p.via (growAt F sh))).via spread := by
  simp only [own, via_via, via_call, route_eq hs]
variable (pr : F.R.St → W → Prog _ F.Ans (Option P)) (vf vf') (T : Tester F.R.St W P F.Ans) (wit : F.R.St → Option W)
theorem real_eq (g) (c : Ask G (Cp F ⊕ F.Pts) F.R.St Unit) : ((onward F g c).via (proving (bare rel pr vf) wit)).via F.route =
    ((proving (RG := RG) (bare rel (fun s w => (pr s w).via (growAt F sh)) vf') wit c).via (onRight (onRight (mask F g)))).via spread := by
  rcases c with x | (c | c) | s
  · rfl
  · rfl
  · by_cases h : treeAt F c
    · simp [onward, proving, onRight, h, mask_on F h]; rfl
    · simp [onward, proving, onRight, h, route_off F h, mask_off F h]; rfl
  · simp only [onward, via_call, proving]
    rcases wit s with _ | w; rfl
    simp only [Option.elim_some, own_route hs, own_onRight, bare, via_via, grow_mask]
variable (sh) in
def grown : Tester F.R.St W P (Both F) :=
  { σ := T.σ, start := T.start, simulate s u := (T.simulate s u).via (growAt F sh)
    guess u := fun | .inl _ => none | .inr c => T.guess u c
    set u b := fun | .inl _ => none | .inr c => T.set u b c }
theorem sim_eq (hT : ∀ u b c, treeAt F c → T.set u b c = none) (g) (c : Ask G (Cp F ⊕ F.Pts) F.R.St Unit) (u) :
    ((onward F g c).serve (T.host wit) u).via F.route = (((grown sh T).host (RG := RG) wit c u).via (onRight (onRight (mask F g)))).via spread := by
  rcases c with x | (c | c) | s
  · rfl
  · rfl
  · by_cases h : treeAt F c
    · simp [onward, Tester.host, Tester.answer, grown, hT _ _ _ h, onRight, h, mask_on F h]; rfl
    · simp only [onward, h, serve_call, Tester.host, Tester.answer, grown, if_false, Bool.false_eq_true]
      generalize T.set _ _ _ = o
      rcases o with _ | v
      · simp [onRight, route_off F h, mask_off F h]; rfl
      · rfl
  · simp only [onward, serve_call, Tester.host]
    split
    · simp only [via_map, own_route hs, own_onRight, grown, via_via, grow_mask]
    · rfl
theorem gap_grown [Fintype F.Pts] (hT : ∀ u b c, treeAt F c → T.set u b c = none) (E : Env G RG) {B : Asker RG (Both F) F.R.St Unit P Prop} {q d h n ε}
    (pl : Vole.Plays 1 q d h n B) (H : ∀ p : Asker RG (Two F.Ans F.MoreAns) F.R.St Unit P Prop, Vole.Plays 1 q d h n p →
      Prod.fst <$> (p.via F.split).serve remember [] = p.via F.split →
      |(F.world E).Pr (((p.via F.split).via (proving (bare rel pr vf) wit)).via F.route) -
        (F.world E).Pr ((Prod.fst <$> (p.via F.split).serve (T.host wit) (T.start, [])).via F.route)| ≤ ε) :
    gap (bare rel (fun s w => (pr s w).via (growAt F sh)) vf') (grown sh T)
      (Core.beside E (Core.beside (Core.idealCipher (F.Seed × F.A) F.Seed) (.random Pt.law))) wit (kept true B) ≤ ε := by
  have : ∀ x, Nonempty (RG x) := fun x => ⟨(E.answer x E.start.support_nonempty.some).support_nonempty.some.1⟩
  have : ∀ x, Nonempty (Both F x) := fun | .inl _ => inferInstanceAs (Nonempty F.Seed) | .inr c => inferInstanceAs (Nonempty c.Ans)
  refine (((mix_mask Pt.law {c | treeAt F c = false}).beside _).beside E).gap fun g => ?_
  have pl' : Vole.Plays 1 q d (h + n * 0) n ((kept true B).via (inward F g)) := by
    rw [via_eq]
    refine plays_serve (host := fun x u => (·, u) <$> inward F g x) (plays_kept pl true) (fun c u o => ⟨_, ?_, rfl⟩) (fun s u => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩) _
    rcases c with x | (c | c) | s
    · exact reads_call _ rfl
    · exact reads_call (.hash _) rfl
    · rw [inward]; split
      exacts [trivial, reads_call (.hash _) rfl]
    · cases o
  have one : Prod.fst <$> ((kept true B).via (onward (RG := RG) F g)).serve remember [] = (kept true B).via (onward F g) := by
    refine Once.remember (T := fun _ _ => True) (c := []) ?_
    rw [via_eq]
    refine ((once_kept B).serve id (fun c u l => ?_) (l' := []) (fun _ => id) ()).map fun _ _ _ => trivial
    rcases c with x | (c | c) | s
    · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
    · rw [onward]; split
      exacts [.inl rfl, .inl fun _ => rfl]
    · exact .inr ⟨s, rfl, fun n => ⟨n, fun _ => rfl⟩⟩
  have := H _ pl' (by rwa [inward_split])
  have c (p : World RG (Both F) Prop) : (Core.beside E (Core.beside (Core.idealCipher (F.Seed × F.A) F.Seed) (.random Pt.law))).Pr p =
      (F.world E).Pr (p.via spread) := by rw [Env.Pr, Env.Pr, CipherTree.world, law_spread]
  rw [c, c]
  rw [inward_split] at this
  simp only [via_via (p := kept true B), real_eq hs pr vf vf', via_map, Common.via_serve, serve_via (p := kept true B), sim_eq hs T wit hT] at this ⊢
  exact this
end Any
end Ctr
open Ctr
variable {F : Whole} {K : Blocks F} {T R J W Wit G α : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z}
  [Fintype L.St] [Nonempty L.St] (Y : Layout K L) (U : L.Use Wit) {RG : G → Type}
namespace Layout
theorem short_eq (σ) : Y.form.short (RG := RG) σ = pure ((), σ.2) := by
  have h : ∃ x, Y.form.name x = σ := ⟨_, rfl⟩
  refine congrArg pure ((dif_pos h).trans ?_)
  rw [show h.choose = σ from h.choose_spec]; rfl
theorem grow_eq : Y.grow = growAt Y.form fun σ => ((), σ.2) := funext fun c => by cases c <;> rfl
theorem blank_off {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z W : Type} {V : Z → Type} {O : Ops R Z V} {X : Faker O} (B : Blank R W) (T : O.Tells X)
    (once u b c) (h : ∀ m : O.Kept X, X.install m.plan m.v.h c = none) (h' : ∀ m, T.guess m c = none) : (B.tester T once).set u b c = none := by
  have a {α β γ} (l : List (α × Option γ)) (f : γ → Option β) (e : ∀ m, f m = none) :
      (l.findSome? fun y => y.2.bind f) = none := List.findSome?_eq_none_iff.2 fun y _ => by cases y.2; exacts [rfl, e _]
  simp only [Blank.tester, Blank.target]
  erw [a u _ h, a u (fun m => (T.guess m c).map (m, ·)) fun m => by rw [h']; rfl]
  cases b <;> rfl
abbrev inner := Blank.tester (S := Y.form.S) (blank U) (hashedTells Y.form.faker ⟨fun _ _ => none, fun _ _ _ => none⟩) True
abbrev prover (s : L.St) (w : Wit) := Y.form.ops.prove (s, (blank U).say s w) ((blank U).str s w)
theorem tester_eq : Y.tester U = grown (F := Y.form) (fun σ => ((), σ.2)) (Y.inner U) := by
  unfold tester grown; rw [← grow_eq]; dsimp only
  congr 1 <;> funext <;> split <;> rfl
theorem inner_tree (u b c) (h : treeAt Y.form c) : (Y.inner U).set u b c = none :=
  blank_off _ _ _ u b c (fun _ => by cases c <;> first | rfl | cases h) fun _ => by cases c <;> first | rfl | cases h
theorem inner_gap (fine : Y.form.Fine) (big : Y.form.blocks < card F.Seed) (nz : U.Nonzero) (μ) {E : Env G RG} (st : Math.Steady E) {wit}
    (v : ∀ s, ∀ w ∈ wit s, U.rel s w) {q d h n} (p : Y.form.Player RG Prop) (pl : Vole.Plays 1 q d h n p)
    (one : Prod.fst <$> (p.via Y.form.split).serve remember [] = p.via Y.form.split) :
    |(Y.form.world E).Pr (((p.via Y.form.split).via (proving (bare U.rel (Y.prover U) fun _ _ => pure false) wit)).via Y.form.route) -
      (Y.form.world E).Pr ((Prod.fst <$> (p.via Y.form.split).serve ((Y.inner U).host wit) ((Y.inner U).start, [])).via Y.form.route)| ≤
      Y.form.bound μ n (Core.work q d h) (n.choose (μ + 1) / card (Unit × K.B) ^ μ) := by
  have H := sentHides Y.form 1 μ fine big rfl rfl G Unit RG E ((blank U).wits RG wit) (fun _ => ()) _ q d _ n st (wits_valid U nz v) pl
  simp only [if_true, one, Nat.cast_one, one_mul] at H
  have a (μ : PMF (Unit → Y.form.z.Key)) := (((Same.right (sample μ) fun κ => real_same (RG := Two RG Y.form.MoreAns) U Y.form.faker False 0 (fun _ => κ ()) wit
    (p.via Y.form.split)).trans (Same.sample_const _ _)).via Y.form.route).pr (Y.form.world E)
  have b := ((blanks _ _ _ _ _ Prop _ (Two RG Y.form.MoreAns) _ Y.form.faker (hashedTells Y.form.faker ⟨fun _ _ => none, fun _ _ _ => none⟩) (blank U) U.rel True wit
    (p.via Y.form.split) (blank_ok U) v (blind U _)).via Y.form.route).pr (Y.form.world E)
  refine le_of_eq_of_le (congrArg₂ (fun x y => |x - y|) (.trans ?_ (a _).symm) b) H
  refine ((Same.via_host _ fun c => ?_).via _).pr _
  rcases c with x | c | s
  iterate 2 exact .refl _
  simp only [proving]
  rcases wit s with _ | w; exact .refl _
  exact Same.via (Same.sample_pure ((blank U).str s w, (blank U).say s w) fun y => Y.form.ops.prove (s, y.2) y.1).symm _
theorem hides (fine : Y.form.Fine) (big : Y.form.blocks < card F.Seed) (nz : U.Nonzero) (μ) :
    Hides (Y.system U) (Y.tester U) (Core.beside (cipher F) (.random Pt.law)) true fun q d h n =>
      Y.form.bound μ n (Core.work q d h) (n.choose (μ + 1) / card (Unit × K.B) ^ μ) := fun G RG E wit B q d h n st v pl => by
  have := @gap_grown Y.form _ G Wit _ RG U.rel Y.short_eq (Y.prover U) (fun _ _ => pure false) (Y.system U).verify (Y.inner U) wit Y.points
    (Y.inner_tree U) E B q d h n _ pl (Y.inner_gap U fine big nz μ st v)
  rw [tester_eq, system, grow_eq]; rw [system, grow_eq] at this; exact this
end Layout
end Vrf.Transparency.Post
