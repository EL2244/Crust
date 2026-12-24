import Hiding.HideGames
import Hiding.Proofs.HidesJoin
import Hiding.Plants.ModeGap
import Authority.AuthorityProofs.GapGamesProof
/-! Proof of HideGames. Each side of a game is a play after a swap of coins with the challenge. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
set_option exponentiation.threshold 500
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core MarkedBlocks WithheldRelease
namespace HideGap
variable {α β γ : Type} {W : Warden} {B : Prover W.Files} {n : ℕ} {σ σ' : ℕ → Option (Lot × Luck)}

/-! ## Programs cut at a request -/
theorem then_play (f : α → Hg W.Files β) (e : β → ℕ → Q γ) (Z : Hg W.Files α) : (Z.andThen f).play B n σ e = Z.play B n σ fun y => (f y).play B n σ e := by
  induction Z <;> funext j <;> simp only [Hg.andThen, Hg.play, *]
theorem cut_zero {m} (e : α → ℕ → Q β) (Z : Hg W.Files α) (i) : (Z.cut 0).play B m σ' (fun u _ => u.play B n σ e i) i = Z.play B n σ e i := by
  induction Z with
  | ask _ _ ih | plant _ _ ih => simp only [Hg.cut, Hg.play, ih]
  | _ => rfl
theorem cut_succ (f : Hg W.Files α → Q β) (Z : Hg W.Files α) : ∀ j i m, i + j = m →
    (Z.cut (j + 1)).play B n σ (fun u _ => f u) i = (Z.cut j).play B n σ (fun u _ => (u.cut 1).play B n σ (fun v _ => f v) m) i := by
  induction Z with
  | out => exact fun _ _ _ _ => rfl
  | ask _ _ ih => exact fun j i m h => congrArg _ (funext fun a => ih a j i m h)
  | plant _ _ ih => exact fun j i m h => congrArg _ (funext fun _ => ih j i m h)
  | prove _ _ _ _ ih | approve _ _ _ _ _ ih =>
    rintro (_ | j) i m h
    · cases h; rfl
    · simp only [Hg.cut, Hg.play, fun y => ih y j (i + 1) m (by omega)]
theorem cut_all (Z : Hg W.Files α) : ∀ j i m, i + j = m → (Z.cut j).play B n σ (fun u _ => u.play B n σ (fun o _ => .done o) m) i = Z.play B n σ (fun o _ => .done o) i := by
  induction Z with
  | out => exact fun _ _ _ _ => rfl
  | ask _ _ ih => exact fun j i m h => congrArg _ (funext fun a => ih a j i m h)
  | plant _ _ ih => exact fun j i m h => congrArg _ (funext fun _ => ih j i m h)
  | prove _ _ _ _ ih | approve _ _ _ _ _ ih =>
    rintro (_ | j) i m h
    · cases h; rfl
    · simp only [Hg.cut, Hg.play, fun y => ih y j (i + 1) m (by omega)]
def Stop : Hg W.Files α → Prop
  | .ask .. | .plant .. => False
  | _ => True
theorem cut_loc {f f' : Hg W.Files α → Q β} (s : ∀ u, Stop u → f u = f' u) (Z : Hg W.Files α) : ∀ j i, (∀ m < i + j, σ m = σ' m) →
    (Z.cut j).play B n σ (fun u _ => f u) i = (Z.cut j).play B n σ' (fun u _ => f' u) i := by
  induction Z with
  | out => exact fun _ _ _ => s _ trivial
  | ask _ _ ih => exact fun j i h => congrArg _ (funext fun a => ih a j i h)
  | plant _ _ ih => exact fun j i h => congrArg _ (funext fun _ => ih j i h)
  | prove _ _ _ _ ih | approve _ _ _ _ _ ih =>
    rintro (_ | j) i h
    · exact s _ trivial
    · simp only [Hg.cut, Hg.play, h i (by omega), fun y => ih y j (i + 1) fun m l => h m (by omega)]
theorem late (e : α → ℕ → Q β) (Z : Hg W.Files α) : ∀ i, (∀ m, i ≤ m → σ m = none) → Z.play B 1 σ e i = Z.play B 2 σ e i := by
  induction Z with
  | out => exact fun _ _ => rfl
  | ask _ _ ih => exact fun i h => congrArg _ (funext fun a => ih a i h)
  | plant _ _ ih => exact fun i h => congrArg _ (funext fun _ => ih i h)
  | prove _ _ _ _ ih | approve _ _ _ _ _ ih => 
    intro i h
    simp only [Hg.play, h i le_rfl, Option.filter_none, Option.elim_none, fun y => ih y (i + 1) fun m l => h m (by omega)]
theorem out_res {f f' : β → Q α} : ∀ (t : Q β) l g ms, (∀ b, t.res g l = some b → f b = f' b) →
    (l.foldl goZ ⟨t.bind f, g, ms⟩).t.out = (l.foldl goZ ⟨t.bind f', g, ms⟩).t.out
  | .done b, _, _, _, h => by rw [Q.bind, Q.bind, h b rfl]
  | .ask .., [], _, _, _ => rfl
  | .ask p n k, a :: l, g, ms, h => by simp only [Q.bind, List.foldl_cons, go_ask]; exact out_res (k _) l _ _ h

/-! ## Swaps -/
variable (X : Scene W)
noncomputable abbrev tree (B : Prover W.Files) (n) (x : X.Coins) := (X.whole B x).play B n (cn x.2.1) (fun o _ => .done o) 0
theorem pr_coins (E) : X.pr B n E = (U X.Coins).E fun x => ind (X.sees B x E (tree X B n x)) := by
  have e : ∀ x : X.Coins, tree X B n x = X.Z.top B n (cn x.2.1) x.1 := fun x => by simp only [tree, Scene.whole, Hg.play, then_play]; rfl
  rw [X.pr_eq, E_pair]
  simp only [e]
  exact Law.E_congr _ fun r => Eq.symm (E_pair _)
theorem swap {K : Type} [Nonempty K] {i : Fintype (X.Coins × K)} {s : X.Coins × K → X.Coins × K} (h : Function.Involutive s) (A : X.Coins → Prop) :
    (U X.Coins).E (fun x => ind (A x)) = @Pr _ i fun z => A (s z).1 := by
  have := Fintype.ofInjective (fun b : K => ((Classical.arbitrary _, b) : X.Coins × K)) fun _ _ e => congrArg Prod.snd e
  rw [E_inv h, Pr, mean_pair]; rfl
theorem cn_up {R} (σ : Fin R → Lot × Luck) (j L m) (h : m ≠ j.1) : cn (Function.update σ j L) m = cn σ m := by
  simp only [cn, List.getElem?_ofFn]
  split
  exacts [congrArg _ (Function.update_of_ne (fun e => h (congrArg Fin.val e)) ..), rfl]
theorem cn_at {R} (σ : Fin R → Lot × Luck) (j : Fin R) : cn σ j = some (σ j) := by simp [cn]
theorem upto_bind (x σ j) (f : _ → Q α) : (X.upto B n x σ j).bind f = ((X.whole B x).cut j).play B n (cn σ) (fun u _ => f u) 0 := play_bind ..
theorem req_up (x : X.Coins) (j : Fin X.R) (L) : X.req B n (x.1, Function.update x.2.1 j L, x.2.2) j = X.req B n x j :=
  congrArg (Q.res · _ _) (cut_loc (fun _ _ => rfl) _ _ _ fun m l => cn_up _ _ _ _ (by omega))

/-! ## Leaves -/
noncomputable def hyb (B : Prover W.Files) (j : ℕ) : ℝ := (U X.Coins).E fun x => ind (X.mixed B x x.2.1 j)
theorem hyb_zero : hyb X B 0 = X.pr B 1 Play.Says := by
  rw [pr_coins]; exact Law.E_congr _ fun x => congrArg (ind <| X.sees B x _ ·) ((play_bind ..).trans (cut_zero ..))
theorem hyb_last : hyb X B X.R = X.pr B 2 Play.Says := by
  rw [pr_coins]
  exact Law.E_congr _ fun x => congrArg (ind <| X.sees B x _ ·) ((play_bind ..).trans <|
    (cut_loc (fun u _ => late _ u _ fun m l => by simp [l]) _ _ _ fun _ _ => rfl).trans (cut_all _ _ _ _ (Nat.zero_add _)))
theorem blank (j : Fin X.R) : hyb X B (j + 1) = Blank (X.onLeaves B j) := by
  refine (swap X (K := Scene.Leaf → Wd 64) (s := fun z => ((z.1.1, Function.update z.1.2.1 j ({(z.1.2.1 j).1 with leaf := fun g p => z.2 (.inl (g, p))},
    {(z.1.2.1 j).2 with leaf := fun p => z.2 (.inr p)}), z.1.2.2), Sum.elim (fun i => (z.1.2.1 j).1.leaf i.1 i.2) (z.1.2.1 j).2.leaf)) (fun z => ?_) _).trans rfl
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (funext fun i => ?_) <;> simp only [Function.update_self, Function.update_idem]
  exacts [Function.update_eq_self .., by cases i <;> rfl]
/-- Places from 2^16 on are never read. -/
def trim {Fl : Type} (B : Prover Fl) : Prover Fl := {B with places := fun s => (B.places s).filter (· < 65536)}
theorem co_trim {Fl : Type} (B : Prover Fl) (fl x a) : Lot.co (trim B) fl x a = Lot.co B fl x a := rfl
attribute [local irreducible] tries H frame two List.range Array.range Ans.out sheaf callQ List.finRange in
theorem rel_trim {Fl : Type} (B : Prover Fl) (c fl L J) (e : List Str → Q α) : release B n c fl L J e = release (trim B) n c fl L J e := by
  have m : ∀ s p, p < 65536 → (p ∈ (trim B).places s ↔ p ∈ B.places s) := fun s p l => by simp [trim, l]
  have a : ∀ s, (List.range 65536).filter (· ∈ (trim B).places s) = (List.range 65536).filter (· ∈ B.places s) := fun s =>
    List.filter_congr fun p l => decide_eq_decide.2 (m s p (List.mem_range.1 l))
  have b : ∀ x, L.gp (trim B) n c fl x = L.gp B n c fl x := fun x => funext fun z => by
    unfold Lot.gp gpOf; dsimp only
    rw [Array.map_congr_left (xs := Array.range 65536) fun p o => if_congr (or_congr_right (m _ p (Array.mem_range.1 o))) rfl rfl]; rfl
  rw [release_gp, release_gp, b]
  simp only [relG, a]; rfl
/-- The places that a request opens; salts. -/
def Op (B : Prover W.Files) : Option (Hg W.Files α) → (Fin 7 → Fin 2 → Ans) → (Fin 3 → Ans) → Scene.Leaf → Prop
  | some (.prove _ fl J _), a, _, .inl i => i.2.1 ∈ B.places (Lot.co B fl (hdX J) a)[6]!
  | some (.approve fl ..), _, b, .inr p => p.1 ∈ (W.dev (W.hm fl)).places (rdc 2 (b 2))
  | _, _, _, _ => False
def sal (L : Lot × Luck) : Scene.Leaf → Wd 32 := Sum.elim (fun i => L.1.salt i.1 i.2) L.2.salt
def setSal (L : Lot × Luck) (s : Scene.Leaf → Wd 32) : Lot × Luck := ({L.1 with salt := fun g p => s (.inl (g, p))}, {L.2 with salt := fun p => s (.inr p)})
theorem sal_set (L s) : sal (setSal L s) = s := funext fun | .inl _ | .inr _ => rfl
theorem filt {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {f f' : Lot × Luck → Q α} {a L L'} (i : P ↔ P') (h : P → f L = f' L') :
    ((some L).filter fun _ => P).elim a f = ((some L').filter fun _ => P').elim a f' := by
  by_cases x : P <;> simp [Option.filter_some, ← i, x, h]
attribute [local irreducible] release press callQ allQ lk vk H frame Lot.co in
theorem keyed (j : Fin X.R) : hyb X B j = Keyed h64 (X.leafMsg B j) (X.onLeaves B j) := by
  let o := fun x : X.Coins => Op B (X.req B 2 x j) (x.2.1 j).1.ans (x.2.1 j).2.ans
  refine (swap X (K := Scene.Leaf → Wd 32) (s := fun z => ((z.1.1, Function.update z.1.2.1 j (setSal (z.1.2.1 j) fun i => if o z.1 i then sal (z.1.2.1 j) i else z.2 i), z.1.2.2),
    fun i => if o z.1 i then z.2 i else sal (z.1.2.1 j) i)) (fun z => ?_) _).trans (congrArg _ (funext fun ⟨x, k⟩ => propext ?_))
  · have e : ∀ s, o (z.1.1, Function.update z.1.2.1 j (setSal (z.1.2.1 j) s), z.1.2.2) = o z.1 := fun s => by simp only [o, req_up, Function.update_self]; rfl
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (funext fun i => ?_) <;> simp only [e, Function.update_self, Function.update_idem, sal_set]
    · rw [funext fun i => show (if o z.1 i then if o z.1 i then sal (z.1.2.1 j) i else _ else if o z.1 i then _ else sal (z.1.2.1 j) i) = sal (z.1.2.1 j) i by split <;> rfl]
      exact Function.update_eq_self ..
    · split <;> rfl
  generalize hL : (setSal (x.2.1 j) fun i => if o x i then sal (x.2.1 j) i else k i) = L
  simp only [Scene.onLeaves, Scene.mixed, Scene.sees, Play.says_iff, Play.fin', Q.init]
  generalize hM : ((_, _) : Lot × Luck) = M
  let s := fun L => cn (Function.update x.2.1 j L)
  let f := fun u : Hg W.Files (Out B.V) => u.play B 1 (s L) (fun o _ => .done o) j
  let f' := fun u : Hg W.Files (Out B.V) => (u.cut 1).play B 2 (s M) (fun v _ => v.play B 1 (s M) (fun o _ => .done o) (j + 1)) j
  have a : (X.upto B 2 x (Function.update x.2.1 j L) j).bind f = (X.upto B 2 x x.2.1 j).bind fun u => if Stop u then f u else f' u :=
    by rw [upto_bind, upto_bind]; exact cut_loc (fun u h => (if_pos h).symm) _ _ _ fun m l => cn_up _ _ _ _ (by omega)
  have b : ((X.upto B 2 x (Function.update x.2.1 j M) (j + 1)).bind fun v => v.play B 1 (s M) (fun o _ => .done o) (j + 1)) = (X.upto B 2 x x.2.1 j).bind f' :=
    by rw [upto_bind, upto_bind, cut_succ _ _ _ _ _ (Nat.zero_add _)]; exact cut_loc (fun _ _ => rfl) _ _ _ fun m l => cn_up _ _ _ _ (by omega)
  erw [a, b, out_res (f' := f') _ _ _ _ fun u r => ?_]
  replace r : X.req B 2 x j = some u := r
  have c : ∀ Z : Hg W.Files (Out B.V), Z.play B 1 (s L) (fun o _ => .done o) (j + 1) = Z.play B 1 (s M) (fun o _ => .done o) (j + 1) := fun Z =>
    play_loc _ _ _ fun m l => (cn_up _ _ _ _ (by omega)).trans (cn_up _ _ _ _ (by omega)).symm
  have d : ∀ L, s L j = some L := fun L => (cn_at ..).trans (congrArg _ (Function.update_self ..))
  have t : ∀ {P : Prop}, (1 < 4 → P) ↔ (2 < 4 → P) := by simp
  cases u with
  | out => exact if_pos trivial
  | ask | plant => exact if_neg id
  | prove c' fl J u =>
    refine (if_pos trivial).trans ?_
    simp only [f, f', Hg.cut, Hg.play, cut_zero, c, d]
    refine congrArg _ (funext fun a => filt (by rw [t]) fun h => ?_)
    subst hL hM
    rw [rel_trim, rel_trim B (n := 2)]
    refine PlantedCases.gap12 _ (x.2.1 j).1.salt _ _ fun z m p => ?_
    have g : J[(Fin.ofNat 8 z.2).1]? = some z.1 := by
      have := List.mem_zipIdx_iff_getElem?.1 m
      rwa [show (Fin.ofNat 8 z.2).1 = z.2 from Nat.mod_eq_of_lt ((List.getElem?_eq_some_iff.1 this).1.trans_le h.2.1.hd.2.2)]
    have v : p < 65536 → (Fin.ofNat 65536 p).1 = p := Nat.mod_eq_of_lt
    rw [co_trim]
    refine ⟨fun w => ?_, fun l w => ?_⟩
    · have ⟨w, l⟩ := List.mem_filter.1 w
      exact (if_pos (by simp only [o, r, Op, v (of_decide_eq_true l)]; exact w)).symm
    · have y : ¬ o x (.inl (.ofNat 8 z.2, .ofNat _ p)) := by
        simp only [o, r, Op, v l]; exact fun y => w (List.mem_filter.2 ⟨y, decide_eq_true l⟩)
      simp only [setSal, if_neg y, Scene.leafMsg, r, h64, ← Gap.frame_pre, Fin.getElem?_fin, g, v l, Option.elim_some]; rfl
  | approve fl q z pc u =>
    refine (if_pos trivial).trans ?_
    simp only [f, f', Hg.cut, Hg.play, cut_zero, c, d]
    refine filt (by rw [t]) fun h => ?_
    subst hL hM
    simp only [o, r, Op, Scene.leafMsg, setSal, Nat.reduceLT, if_true]
    exact Gap.press34 fun p => k (.inr p)

/-! ## Shadow: the run does not read the digests -/
theorem run_shade (s) : ∀ (t : Q α) (l : List Ans) g ms ms', (l.foldl goZ ⟨t.shade s, g, ms⟩).g = (l.foldl goZ ⟨t, g, ms'⟩).g ∧ (t.shade s).res g l = t.res g l
  | .done _, [], _, _, _ | .ask .., [], _, _, _ => ⟨rfl, rfl⟩
  | .done o, _ :: l, _, _, _ => ⟨(run_shade s (.done o) l _ _ _).1, rfl⟩
  | .ask _ none k, _ :: l, _, _, _ | .ask _ (some _) k, _ :: l, _, _, _ => run_shade s (k _) l _ _ _
abbrev Sh (t t' : Q α) : Prop := t.shade [] = t'.shade []
theorem sh_call {a ro d} {m m' : Option Mark} {k k' : Ans → Q α} (h : m.map ({· with shade := []}) = m'.map ({· with shade := []})) (u : ∀ y, Sh (k y) (k' y)) :
    Sh (callQ a ro d m k) (callQ a ro d m' k') := by simp only [Sh, callQ, Gap.chain_shade, h, funext u]
theorem sh_mark (z : Mark) (s) : (some z).map ({· with shade := []}) = (some {z with shade := s}).map ({· with shade := []}) := rfl
theorem sh_rounds {d : Rz} {v tag put use} {e e' : List Str → Q α} (u : ∀ y, Sh (e y) (e' y)) :
    ∀ L w l ds ns cs, Sh (rounds d tag put use e L w l ds ns cs) (rounds {d with w' := v} tag put use e' L w l ds ns cs)
  | [], _, _, _, _, _ => u _
  | _ :: L, _, _, _, _, _ => by
    refine tries_rel (R := Sh) (fun _ _ _ _ v => ?_) (fun z => ?_) ..
    exacts [sh_call rfl fun a => v a fun _ => rfl, by cases z; exacts [u _, sh_rounds u L ..]]
def setKey (L : Lot × Luck) (a b : Wd 32) : Lot × Luck := ({L.1 with key' := a}, {L.2 with key' := b})
attribute [local irreducible] rounds sheaf callQ in
theorem sh_play (h : ∀ j, (σ j).map (setKey · default default) = (σ' j).map (setKey · default default)) (e : α → β) (Z : Hg W.Files α) :
    Sh (Z.play B n σ (fun o _ => .done (e o)) 0) (Z.play B n σ' (fun o _ => .done (e o)) 0) := by
  have r : ∀ {m} p (k k' : Ans → Q β), (∀ y, Sh (k y) (k' y)) → Sh (.ask p m k) (.ask p m k') := fun p _ _ h => congrArg (Q.ask p _) (funext h)
  rw [play_eq, play_eq]
  refine gen_rel (R := fun _ => Sh) (N := fun _ _ _ => Sh) .rfl (fun j => by simpa using congrArg Option.isSome (h j)) (fun _ => r) (fun _ _ _ h => ⟨h, fun _ _ => h⟩)
    (fun _ _ _ _ => sh_call rfl) (fun _ _ _ _ _ _ _ h => r _ _ _ fun _ => h) (fun j L m L' m' e e' u => ?_) (fun _ _ => rfl) Z 0
  have := h j
  rw [show σ j = _ from m, show σ' j = _ from m'] at this
  have := congrArg (setKey · L'.1.key' L'.2.key') (Option.some.inj this).symm
  obtain ⟨a, b, rfl⟩ : ∃ a b, L' = setKey L a b := ⟨L'.1.key', L'.2.key', this⟩
  exact ⟨fun _ _ _ _ => sh_rounds u .., fun _ _ _ _ => idle_rel (R := Sh) r (sh_call (sh_mark ..) fun _ => sh_call (sh_mark ..) fun _ => sh_call (sh_mark ..) fun _ => u _)⟩
/-- A mark of the run lies in the first part of the tree, or in the rest. -/
theorem ms_bind {Φ} {f : β → Q α} {z} : ∀ (t : Q β) (l : List Ans) g ms, All Φ t → z ∈ (l.foldl goZ ⟨t.bind f, g, ms⟩).ms → z ∈ ms ∨ Φ z.2 ∨
    ∃ b g' ms' l', z ∉ ms' ∧ z ∈ (l'.foldl goZ ⟨f b, g', ms'⟩).ms ∧ ∀ h : β → Q γ, (t.bind h).res g l = (h b).res g' l'
  | .done b, l, g, ms, _, h => (Classical.em _).imp_right fun u => .inr ⟨b, g, ms, l, u, h, fun _ => rfl⟩
  | .ask .., [], _, _, _, h => .inl h
  | .ask p m k, a :: l, g, ms, u, h => by
    simp only [Q.bind, List.foldl_cons, go_ask] at h
    rcases ms_bind (k _) l _ _ (u.2 _) h with v | v
    · refine (List.mem_append.1 v).imp_right fun v => .inl ?_
      cases m <;> simp at v
      exact v ▸ u.1 _ rfl
    · exact .inr v
theorem ms_done {o : α} : ∀ (l : List Ans) g ms, (l.foldl goZ ⟨.done o, g, ms⟩).ms = ms
  | [], _, _ => rfl
  | _ :: l, _, _ => (ms_done l ..).trans (List.append_nil _)
/-- The digest in the marks of the request u on the coins L. -/
def Own (B : Prover W.Files) (n : ℕ) (L : Lot × Luck) (m : Mark) : Hg W.Files α → Prop
  | .prove c fl J _ => let G := GOf B n c fl J L.1; m.u = 1 ∧ m.shade = (sheaf 0 0 (c1z L.1.key' (G[0]?.elim [] (·.2.1)) :: (wOf G).tail) 2 0).take 128
  | .approve fl q z pc _ => let a := apOf n W (W.hm fl) q z pc L.2; m.u = 0 ∧ m.shade = (H (c1Of a.1 (rtOf a.2.1 a.2.2.x) L.2.key')).take 60
  | _ => False
attribute [local irreducible] rounds sheaf callQ bodyOf apOf in
theorem all_own {Z} (q : Rq Z) (i) : All (fun m => 2 ≤ m.u ∨ ∃ L ∈ σ i, Own B n L m Z) (Z.play B n σ (fun y _ => .done y) i) := by
  generalize hΦ : (fun m : Mark => 2 ≤ m.u ∨ ∃ L ∈ σ i, Own B n L m Z) = Φ
  have c : ∀ {a ro d m} {k : Ans → Q (List Str)}, (∀ x ∈ m, Φ x) → (∀ y, All Φ (k y)) → All Φ (callQ a ro d m k) := fun h u => by unfold callQ; exact All.chain h u ..
  have k : ∀ l (y : List Str), All Φ (allQ l (.done y) (flag 3 (.done []))) := fun l y =>
    all_rel (R := fun t _ : Q (List Str) => All Φ t) (a := .done y) (b := flag 3 (.done [])) (a' := .done []) (b' := .done []) al trivial ⟨fun | _, rfl => hΦ ▸ Or.inl (by decide), fun _ => trivial⟩ l
  have o : ∀ {P : Prop} {_ : Decidable P} {f : Lot × Luck → Q (List Str)}, (∀ L ∈ σ i, P → All Φ (f L)) → All Φ (((σ i).filter fun _ => P).elim (.done []) f) := fun {P _ _} h => by
    revert h; cases σ i
    exacts [fun _ => trivial, fun h => by by_cases x : P <;> simp only [Option.filter, x, decide_true, decide_false, if_true]; exacts [h _ rfl x, trivial]]
  rw [play_eq]
  cases q with
  | prove c' fl J =>
    refine c nofun fun a => o fun L m x => ?_
    unfold relT
    refine rounds_rel (R := fun t _ : Q (List Str) => All Φ t) (tag' := fun _ _ _ => 1) (put' := fun _ _ => none) (e' := .done)
      (fun _ _ _ _ _ _ _ _ h => c (fun _ e => ?_) fun _ => h _ fun _ => rfl) (fun _ => k ..) ..
    cases e; subst hΦ
    refine .inr ⟨L, m, rfl, ?_⟩
    obtain _ | ⟨y, J⟩ := J
    exacts [absurd x.2.1.hd.2.1 (lt_irrefl _), rfl]
  | approve fl q z pc =>
    have s : ∀ L ∈ σ i, ∀ a b c d, let x := apOf n W (W.hm fl) q z pc L.2; ∀ m ∈ some (⟨0, a, b, c, (H (c1Of x.1 (rtOf x.2.1 x.2.2.x) L.2.key')).take 60, d⟩ : Mark), Φ m :=
      fun L m _ _ _ _ _ e => by cases e; subst hΦ; exact .inr ⟨L, m, rfl, rfl⟩
    exact o fun L m x => idle_rel (R := fun t _ : Q (List Str) => All Φ t) (t' := .done []) al (c (s L m _ _ _ _) fun _ => c (s L m _ _ _ _) fun _ => c (s L m _ _ _ _) fun _ => k ..)
/-- The mark z of a run of t is old, or names a word or a failure, or belongs to the request in which some c d ends. -/
def Src (B : Prover W.Files) (n : ℕ) (σ : ℕ → Option (Lot × Luck)) (z : Pt × Mark) (i : ℕ) (t : Q α) (c : ℕ → Q (Hg W.Files α)) : Prop := ∀ (l : List Ans) g ms,
  z ∈ (l.foldl goZ ⟨t, g, ms⟩).ms → z ∈ ms ∨ 2 ≤ z.2.u ∨ ∃ d u, ∃ L ∈ σ (i + d), (c d).res g l = some u ∧ Own B n L z.2 u
theorem marks {z} (Z : Hg W.Files α) : ∀ i, Src B n σ z i (Z.play B n σ (fun o _ => .done o) i) fun d => (Z.cut d).play B n σ (fun t _ => .done t) i := by
  have a : ∀ {p m i} {t : Ans → Q α} {c : Ans → ℕ → Q (Hg W.Files α)}, (∀ x ∈ m, 2 ≤ x.u) → (∀ y, Src B n σ z i (t y) (c y)) →
      Src B n σ z i (.ask p m t) fun d => .ask p m (c · d) := fun {p m _ t c} h ih l g ms e =>
    (ms_bind (Φ := (2 ≤ ·.u)) (f := t) (.ask p m .done) l g ms ⟨h, fun _ => trivial⟩ e).imp_right fun
      | .inl v => .inl v
      | .inr ⟨b, _, _, _, u, v, w⟩ => ((ih b _ _ _ v).resolve_left u).imp_right fun ⟨d, t, L, m, x, y⟩ => ⟨d, t, L, m, (w (c · d)).trans x, y⟩
  have r : ∀ {Y Z i} {t : List Str → Q α} {c : List Str → ℕ → Q (Hg W.Files α)} {c' : ℕ → Q (Hg W.Files α)}, Rq Y → (∀ L m, Own B n L m Y → Own B n L m Z) → c' 0 = .done Z →
      (∀ y, Src B n σ z (i + 1) (t y) (c y)) → (∀ d, (Y.play B n σ (fun y _ => .done y) i).bind (c · d) = c' (d + 1)) →
      Src B n σ z i ((Y.play B n σ (fun y _ => .done y) i).bind t) c' := fun {_ _ i _ _ _} q o c ih s l g ms e =>
    (ms_bind (γ := Hg W.Files α) _ l g ms (all_own q i) e).imp_right fun
      | .inl (.inl h) => .inl h
      | .inl (.inr ⟨L, m, h⟩) => .inr ⟨0, _, L, m, by rw [c]; rfl, o _ _ h⟩
      | .inr ⟨b, _, _, _, u, v, w⟩ => ((ih b _ _ _ v).resolve_left u).imp_right fun ⟨d, t, L, m, x, y⟩ =>
        ⟨d + 1, t, L, by rwa [← add_assoc, add_right_comm], by rw [← s, w, x], y⟩
  induction Z with
  | out => exact fun _ _ _ _ h => .inl ((congrArg (z ∈ ·) (ms_done ..)).mp h)
  | ask p k ih => exact fun i => a nofun (ih · i)
  | plant d k ih => exact fun i => a (fun | _, rfl => le_rfl) fun _ => ih i
  | prove c fl J k ih => exact fun i l g ms h => r (.prove c fl J) (fun _ _ => id) rfl (ih · _) (fun _ => play_bind ..) l g ms (by rw [play_bind]; exact h)
  | approve fl q y pc k ih => exact fun i l g ms h => r (.approve fl q y pc) (fun _ _ => id) rfl (ih · _) (fun _ => play_bind ..) l g ms (by rw [play_bind]; exact h)
/-- The coins of x, with other keys key'. -/
abbrev rekey (x : X.Coins) (a b : Fin X.R → Wd 32) : X.Coins := (x.1, fun j => setKey (x.2.1 j) (a j) (b j), x.2.2)
theorem cn_key (x : X.Coins) (a b j) : (cn (rekey X x a b).2.1 j).map (setKey · default default) = (cn x.2.1 j).map (setKey · default default) := by
  simp only [cn, List.getElem?_ofFn]; split <;> rfl
theorem req_key (x a b j) : X.req B n (rekey X x a b) j = X.req B n x j :=
  (run_shade [] _ _ _ [] []).2.symm.trans ((congrArg (Q.res · _ _) (sh_play (cn_key X x a b) id _)).trans (run_shade [] _ _ _ [] []).2)
theorem asked {V T} (P : Play V 0) (ω : Tape T) (p) : (P.fin' (.ofFn ω)).g p ≠ none ↔ ∃ j < T, P.pt (P.eff' ω) j = p := by
  rw [← Play.st_eff', ← Play.ofFn_eff', ← Play.take_all, ← P.G_st _ T le_rfl, Play.G_eq]
  refine ⟨fun h => (Option.ne_none_iff_exists'.1 h).elim fun _ h => (tab_src h).elim fun j h => ⟨j, j.2, h.2.1⟩, fun ⟨j, l, h⟩ n => ?_⟩
  subst h
  by_cases u : Core.tab P.ask0 (P.eff' ω) j (P.pt (P.eff' ω) j) = none
  exacts [Option.some_ne_none _ ((tab_mono l (tab_new (j := ⟨j, l⟩) u)).symm.trans n), u ((CallFormat.tab_ne l.le u).symm.trans n)]
theorem hits_key (x a b f) (S : Str → Prop) : X.hits B n (rekey X x a b) f S → X.hits B n x f S := fun ⟨i, l, h⟩ => by
  have e := (run_shade [] _ (.ofFn x.2.2) (fun _ => none) [] []).1.symm.trans ((congrArg (fun t => ((List.ofFn x.2.2).foldl goZ ⟨t, fun _ => none, []⟩).g)
    (sh_play (B := B) (n := n) (cn_key X x a b) id (X.whole B x))).trans (run_shade [] _ _ _ [] []).1)
  obtain ⟨j, u, v⟩ := (asked ⟨x.1, nofun, tree X B n x⟩ x.2.2 _).1 (fun w => (asked ⟨x.1, nofun, tree X B n (rekey X x a b)⟩ x.2.2 _).2 ⟨i, l, rfl⟩ ((congrFun e _).trans w))
  exact ⟨j, u, v ▸ h⟩
theorem mark_own (x : X.Coins) {m} (h : X.sees B x (·.Marks · m) (tree X B n x)) (l : m.u < 2) : ∃ j : Fin X.R, ∃ u ∈ X.req B n x j, Own B n (x.2.1 j) m u := by
  obtain ⟨z, v, rfl⟩ := List.mem_map.1 ((Play.marks' ..).1 h)
  obtain ⟨d, u, L, a, b, c⟩ := ((marks _ _ _ _ _ v).resolve_left List.not_mem_nil).resolve_left (Nat.not_le.2 l)
  rw [Nat.zero_add] at a
  have l : d < X.R := by simpa using (List.getElem?_eq_some_iff.1 a).1
  obtain rfl : x.2.1 ⟨d, l⟩ = L := Option.some.inj ((cn_at _ ⟨d, l⟩).symm.trans a)
  exact ⟨⟨d, l⟩, u, b, c⟩
theorem GOf_key (c fl J L a b) : GOf B n c fl J (setKey L a b).1 = GOf B n c fl J L.1 := rfl
attribute [local irreducible] H sheaf frame two bodyOf dat lk vk in
theorem shadow_le : X.pr B n Play.Shadow ≤ Keyed h60 (X.shadeMsg B n) (X.onShades B n) + Keyed hTop (X.topMsg B n) (X.onTops B n) := by
  let A := fun (E : Pt → Mark → Prop) (x : X.Coins) => X.sees B x (fun P ω => ∃ m j, P.Marks ω m ∧ j < X.T ∧ E (P.pt ω j) m) (tree X B n x)
  have k : ∀ {Ω} {i : Fintype Ω} [Nonempty Ω] {E E' : Ω → Prop}, (∀ z, E z → E' z) → @Pr _ i E ≤ @Pr _ i E' := fun h => by
    rw [Pr, Pr, mean_eq _ ‹_›, mean_eq _ ‹_›]; exact Law.P_mono _ h
  rw [pr_coins]
  refine (Law.P_mono _ (B := fun x => A (fun p m => m.u = 0 ∧ p.drop 68 = m.shade) x ∨ A (fun p m => m.u = 1 ∧ ∃ no < 2 ^ 29, (p.drop 64).take 60 =
    (H (frame 31 (7 * 2 ^ 40 + 7 * 2 ^ 32 + no) m.shade)).take 60) x) fun x ⟨m, j, a, b, c⟩ => c.imp (⟨m, j, a, b, ·⟩) (⟨m, j, a, b, ·⟩)).trans
    ((Law.P_or ..).trans (add_le_add ?_ ?_))
  · refine (swap X (s := fun z => (rekey X z.1 (fun j => (z.1.2.1 j).1.key') z.2, fun j => (z.1.2.1 j).2.key')) (fun _ => rfl) _).trans_le
      (k fun ⟨x, κ⟩ ⟨m, i, a, b, c, d⟩ => hits_key X x (fun j => (x.2.1 j).1.key') κ _ _ ⟨i, b, ?_⟩)
    obtain ⟨j, u, r, o⟩ := mark_own X _ a (by omega)
    rw [req_key] at r
    refine ⟨j, d.trans ?_⟩
    cases u with
    | approve => simp only [o.2, Scene.shadeMsg, show X.req B n x j = some _ from r, c1Of, h60, ← Gap.two_pre]; rfl
    | prove => exact absurd (c.symm.trans o.1) (by decide)
    | _ => exact o.elim
  · refine (swap X (s := fun z => (rekey X z.1 z.2 fun j => (z.1.2.1 j).2.key', fun j => (z.1.2.1 j).1.key')) (fun _ => rfl) _).trans_le
      (k fun ⟨x, κ⟩ ⟨m, i, a, b, c, no, l, d⟩ => hits_key X x κ (fun j => (x.2.1 j).2.key') _ _ ⟨i, b, ?_⟩)
    obtain ⟨j, u, r, o⟩ := mark_own X _ a (by omega)
    rw [req_key] at r
    refine ⟨j, ⟨no, l⟩, d.trans ?_⟩
    cases u with
    | prove => simp only [o.2, Scene.topMsg, show X.req B n x j = some _ from r, GOf_key]; rfl
    | approve => exact absurd (c.symm.trans o.1) (by decide)
    | _ => exact o.elim
theorem guess {ι : Type} [Fintype ι] {m T} {i : Fintype (ι → Wd m)} (f : ℕ → Str) : (U (ι → Wd m)).P (fun y => ∃ i < T, ∃ j, f i = y j) ≤ Fintype.card ι * T / 256 ^ m := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim ..
  have one : ∀ z : ι × ℕ, (U (ι → Wd m)).P (fun y => f z.2 = y z.1) ≤ 1 / 256 ^ m := fun z =>
    (Gap.guess_le (n := 1) ⟨[z.1], [f z.2], le_rfl, le_rfl, fun y => by simp [eq_comm]⟩).trans_eq (by simp)
  refine (Law.P_mono _ (B := fun y => ∃ z ∈ Finset.univ ×ˢ Finset.range T, f z.2 = y z.1) fun y ⟨i, l, j, e⟩ => ⟨(j, i), by simpa, e⟩).trans
    ((Law.P_exists ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun z _ => one z).trans_eq ?_))
  rw [nsmul_eq_mul, mul_one_div, Finset.card_product, Finset.card_range, Finset.card_univ, Nat.cast_mul]
theorem pow60 : (256 : ℝ) ^ 60 = 2 ^ 480 := by rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
theorem blank_eq {Ω ι R : Type} [Fintype Ω] [Fintype ι] [Fintype R] [Nonempty Ω] [Nonempty R] (D : Ω → (ι → R) → Prop) :
    Blank D = (U Ω).E fun x => (U (ι → R)).P (D x) := mean_pair _ _
theorem blank_shades : Blank (X.onShades B n) ≤ X.R * X.T / 2 ^ 480 := by
  rw [blank_eq]
  exact Law.E_le _ fun x => (guess (ι := Fin X.R) (m := 60) (T := X.T) _).trans_eq (by rw [pow60, Fintype.card_fin])
theorem guess₂ {ι κ : Type} [Fintype ι] [Fintype κ] {m T} {_ : Fintype (ι → κ → Wd m)} (f : ℕ → Str) :
    (U (ι → κ → Wd m)).P (fun y => ∃ i < T, ∃ j k, f i = y j k) ≤ Fintype.card κ * Fintype.card ι * T / 256 ^ m := by
  rw [Law.P, ← E_equiv (Equiv.curry ι κ (Wd m))]
  rw [← Nat.cast_mul, mul_comm (Fintype.card κ), ← Fintype.card_prod]
  exact le_trans (Law.E_mono _ fun y => ind_mono fun ⟨i, l, j, k, e⟩ => ⟨i, l, (j, k), e⟩) (guess (ι := ι × κ) f)
theorem blank_many {N : ℕ} {M : ℝ} (h : N = M) {i : Fintype (Fin N → Wd 60)} (f) :
    Blank (fun x (y : Fin X.R → Fin N → Wd 60) => X.hits B n x f fun s => ∃ j no, s = y j no) ≤ M * X.R * X.T / 2 ^ 480 := by
  rw [blank_eq, ← pow60, ← h]
  exact Law.E_le _ fun x => (guess₂ _).trans_eq (by rw [Fintype.card_fin, Fintype.card_fin])
theorem blank_tops : Blank (X.onTops B n) ≤ 2 ^ 29 * X.R * X.T / 2 ^ 480 := by
  unfold Scene.onTops
  exact blank_many X (by rw [Nat.cast_pow, Nat.cast_ofNat]) _
end HideGap
open HideGap in
theorem hide_games {W : Warden} (B : Prover W.Files) : HideGames B := fun X => by
  have e : X.pr B 1 Play.Says - X.pr B 2 Play.Says = ∑ j, (Keyed h64 (X.leafMsg B j) (X.onLeaves B j) - Blank (X.onLeaves B j)) := by
    simp only [← keyed, ← blank]
    rw [Fin.sum_univ_eq_sum_range fun j => hyb X B j - hyb X B (j + 1), Finset.sum_range_sub', hyb_zero, hyb_last]
  refine ⟨⟨e, e ▸ Finset.abs_sum_le_sum_abs _ _⟩, fun n => ⟨shadow_le X, (shadow_le X).trans ?_⟩⟩
  have k : ∀ {a b c d p q s t : ℝ}, a - b ≤ p → c - d ≤ q → b ≤ s → d ≤ t → a + c ≤ p + q + (t + s) := fun _ _ _ _ => by linarith
  exact (k (le_abs_self _) (le_abs_self _) (blank_shades X) (blank_tops X)).trans_eq (by rw [← add_div, add_mul, add_mul, one_mul]; rfl)
end ByteValidator
#print axioms ByteValidator.hide_games
