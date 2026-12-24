import Vrf.Transparency.Cipher.Proof.Counts
import Vrf.Transparency.Cipher.Proof.Tables
/-! Soundness on the cipher. A commitment is named by the salt that is sent and by its leaf. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Fintype Vrf.Nizk Vrf.Vole Transparency.Lists Qrom Select Symmetric.Keys Function
namespace Ctr
section Via
variable {Z Z' α ι P Seed : Type} {V : Z → Type} {V' : Z' → Type} (f : (z : Z) → Prog Z' V' (V z))
theorem via_all [Fintype ι] (p : ι → Prog Z V α) : (Vole.all p).via f = Vole.all fun i => (p i).via f := by
  simp only [Vole.all, Common.via_map, via_each]
theorem via_allD {β : ι → Type} [Fintype ι] (p : (i : ι) → Prog Z V (β i)) : (allD p).via f = allD fun i => (p i).via f := by
  have this (l : List ι) : (allD.go p l).via f = allD.go (fun i => (p i).via f) l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [allD.go, via_bind, ih, via_pure]
  simp only [allD, Common.via_map, this]
variable (X : P → Seed → Prog Z V (Seed × Seed))
theorem via_grow (t : Tr P ι) (s) : (t.grow X s).via f = t.grow (fun p s => (X p s).via f) s := by
  induction t generalizing s with
  | leaf => rfl
  | node p l r a b => simp only [Tr.grow, via_bind, a, b, via_pure]
theorem via_regrow (hid) (t : Tr P ι) (o) : (t.regrow X hid o).via f = t.regrow (fun p s => (X p s).via f) hid o := by
  induction t generalizing o with
  | leaf => rfl
  | node p l r a b =>
    rw [Tr.regrow, Tr.regrow]; split
    · cases o.head?; rfl; simp only [Option.elim_some, Common.via_map, via_grow]
    · simp only [via_bind, a]
      refine bind_congr fun y => ?_
      rcases y with _ | ⟨x, o⟩; rfl
      simp only [via_bind, b]
      refine bind_congr fun y => ?_
      rcases y with _ | ⟨x, o⟩ <;> rfl
theorem whole_regrow (G : Gadget) {Tail Pad Com Salt : Type} [Fintype Tail] [Fintype Pad] [Fintype Seed] [Fintype Com] [Inhabited Seed]
    [Inhabited Com] {dm ln} (t cap) (X : Salt → P → Seed → Prog Z V (Seed × Seed)) (σ c o) :
    ((wholeTree G (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) t cap X).regrow σ c o).via f =
      (wholeTree G (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) t cap fun σ p s => (X σ p s).via f).regrow σ c o := by
  simp only [wholeTree, via_ite, via_bind]
  erw [via_regrow]
  refine if_congr .rfl rfl (bind_congr fun y => ?_)
  rcases y with _ | ⟨x, o⟩; rfl
  simp only [via_bind]
  erw [via_regrow]
  refine bind_congr fun y => ?_
  rcases y with _ | ⟨x, o⟩ <;> rfl
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
theorem verify_congr {O : Ops R Z V} {O' : Ops R Z' V'} {s π π' σ σ'} (h1 : O.salt s π.sent = pure σ) (h1' : O'.salt s π'.sent = pure σ')
    (e1 : π'.fix = π.fix) (e2 : π'.garbled = π.garbled) (e3 : π'.hidden = π.hidden) (e4 : π'.later.c = π.later.c)
    (h2 : (O.T.regrow σ π.later.c π.opening).via f = O'.T.regrow σ' π.later.c π'.opening)
    (h3 : ∀ i j x, (O.leaf σ i j x).via f = O'.leaf σ' i j x) (h4 : ∀ c e l, (O.hash σ c e l).via f = O'.hash σ' c e l)
    (h5 : ∀ a q, (O.C.accepts s σ a q π.later).via f = O'.C.accepts s σ' a q π'.later) : (O.verify s π).via f = O'.verify s π' := by
  simp only [Ops.verify, Ops.recover, via_bind, h1, h1', pure_bind, e1, e2, e3, e4, h2]
  refine congrArg₂ _ (bind_congr fun o => ?_) (funext fun y => ?_)
  · rcases o with _ | o; rfl
    simp only [via_bind, via_allD, via_ite, h3, h4, via_all, via_pure]
  · rcases y with _ | ⟨a, q⟩; exacts [rfl, h5 a q]
theorem running_congr {X : Space (S := S)} (e) {f f' : (z : Pt R X) → Prog Z' V' z.Ans} (a : ∀ h, f (.one h) = f' (.one h))
    (b : ∀ k h, f (.ask k h) = f' (.ask k h)) (c : ∀ h, f (.chi h) = f' (.chi h)) (d : ∀ h i, f (.grind h i) = f' (.grind h i))
    (d' : ∀ h i, f (.delta h i) = f' (.delta h i)) (s σ x q π) :
    ((Vole.running R X e).accepts s σ x q π).via f = ((Vole.running R X e).accepts s σ x q π).via f' := by
  have r (k a h l) : ((Vole.running R X e).rounds k a h l).via f = ((Vole.running R X e).rounds k a h l).via f' := by
    induction k generalizing h l with
    | zero => rfl
    | succ k ih => simp only [Chain.rounds, via_bind, ih]; simp only [Vole.running, at', via_call, via_pure, b]
  simp only [Chain.accepts, Chain.replay, via_bind, r]
  simp only [Vole.running, at', via_call, via_pure, lastCall, via_bind, via_ite, Common.via_map, a, c, d, d']
/-- `Vole.cipherLeaves` on a running transcript, where the blocks read the salt through `sh`. -/
theorem leaves_short {z : Sizes} {N NO Tops κ B B' : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops] [Fintype κ] [Fintype B]
    [Nonempty B] [Fintype B'] (T : Trees S (fun _ : κ × Bool × B => B) z.Salt) (e : Tops ≃ T.Tops) (leaf sa co) {ε} (D : R.Doom ε) (key : Unit × S.Seed ↪ κ)
    (sh : z.Salt → B') (b : Bool × B' × (Σ i, Idx (S.n i)) → B) (hb : Injective b) (cut : S.Com ↪ B × B) (inj : Injective S.lift)
    (gr : R.Graded (S.dm + 1)) (h1 : card S.Seed ≤ card B)
    (hl : ∀ E σ i j s, cut (val (Symmetric.Keys.cipher E) (leaf σ i j s)).1 =
      (E (key ((), s)) (b (false, sh σ, ⟨i, j⟩)), E (key ((), s)) (b (true, sh σ, ⟨i, j⟩)))) (c) {n}
    (brief : ∀ s π, NoDraw ((ciphered (X := z.space S N NO Tops) T e leaf (Vole.running R _ c) sa co).verify s π) ∧
      Law.Calls Qrom.all ((ciphered (X := z.space S N NO Tops) T e leaf (Vole.running R _ c) sa co).verify s π) n) :
    (ciphered (X := z.space S N NO Tops) T e leaf (Vole.running R _ c) sa co).QSound (Core.beside (Core.idealCipher κ B) (.random Pt.law)) D
      fun q d h => Core.work q d (h + n + nv S R) * max (roundErr S z (card S.Chal) ε) (1 / card B) := fun G RG E a p q d h t pl => by
  let sh' {β} (c : (z.Salt × Σ i, Idx (S.n i)) × β) : (B' × Σ i, Idx (S.n i)) × β := ((sh c.1.1, c.1.2), c.2)
  have hard (Ω τ) := rowA Ω _ Unit κ B _ τ key (fun _ => ()) (fun x => b (false, x)) (fun x => b (true, x)) 1 h1
    ((card_le_of_injective (fun x => b (false, x)) fun _ _ e => (Prod.mk.inj (hb e)).2).trans (Nat.le_self_pow two_ne_zero _))
    (fun _ e => by cases hb e) le_rfl fun _ y => (Set.ncard_le_one (Set.toFinite _)).2 fun x hx x' hx' => by
      rcases hx.2 with u | u <;> rcases hx'.2 with v | v <;> exact (Prod.mk.inj (hb (u.trans v.symm))).2
  have r0 : (0 : ℝ) ≤ (1 : ℕ) / card B := by positivity
  have nv' := le_nv S R
  let μ : Ending (z.space S N NO Tops) := .plain
  have fr (u) : Free (onePS (N := N) (NO := NO) T e sa co leaf (Vole.running R _ c) u) := fun g g' k => onePS_near u fun y hy => k y (label_free hy)
  refine (runningIdeal _ _ _ G _ _ _ _ _ _ RG _ Symmetric.Keys.cipher _ E a (μ.coin _ D) Pt.cell
    (fun u g k => (μ.runChain D (onePS T e sa co leaf (μ.running R c) u) (card S.Chal) c).lucky g Fin.elim0 k) (fun k => !k.free) _
    (fun y => (shownComs cut y).image sh') (fun y => ((μ.named_running c).seen' y.2 y.1).names) p q d h n (R.more + 3) 3 S.width _ _
    (roundErr_nonneg ..) r0 t (fun u => let k := Ending.runChain_ok (μ := μ) D (card S.Chal) (fr u) c
      ⟨fun _ => nofun, nofun, fun _ _ _ _ _ => id, fun g m y l => ⟨(k.last g m y l).1, nofun⟩, k.rare⟩) hard
    (fun _ => Finset.card_image_le.trans (Finset.card_image_le.trans (card_leaves ..).le)) (fun _ => View.names_card _)
    (player_mark (fun _ _ => rfl) pl) (coin_ok' (μ := μ) D brief _) fun u g x _ acc no => ?_).trans ?_
  · obtain ⟨a, -, b⟩ := cipher_forces (key := key) (pt := fun _ => ()) (b := fun x => b (false, sh x.1, x.2)) (b' := fun x => b (true, sh x.1, x.2))
      (μ.named_running c) hl D trivial inj gr acc no seen_cutTo
    exact b.imp (fun ⟨c, hc, w⟩ => ⟨_, Finset.mem_image_of_mem sh' hc, w⟩) fun ⟨k, hk, w⟩ => ⟨k, a ▸ hk, _, μ.running_script c _ _ _ _ _ _ _, w⟩
  · rw [Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (work_le _ _ (by norm_cast; omega)) (le_max_of_le_right (by positivity))
end Via
end Ctr
open Ctr
variable {F : Whole} {K : Blocks F} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z}
  [Fintype L.St] [Nonempty L.St] (Y : Layout K L) (U : L.Use Wit)
namespace Layout
def enc₀ (σ : L.St × K.B) (s : F.Seed) (x : F.P × Bool ⊕ F.Leaf × Fin (Y.b + 2)) : Prog (Cip F) (fun _ => F.Seed) F.Seed :=
  call ((s, ()), true, K.blk (σ.2, Y.ctr x))
def trees : Trees Y.form.S (fun _ : Cip F => F.Seed) (L.St × K.B) := wholeTree F.G F.tree F.cap fun σ p s => do
  pure (← Y.enc₀ σ s (.inl (p, false)), ← Y.enc₀ σ s (.inl (p, true)))
def leaf (σ : L.St × K.B) (i : Fin F.G.τ) (j : Idx (F.G.n i)) (s : F.Seed) : Prog (Cip F) (fun _ => F.Seed) (Y.form.S.Tape i) :=
  Y.cut i <$> Vole.all fun n => Y.enc₀ σ s (.inr (⟨i, j⟩, n))
abbrev ops' := ciphered (X := Y.form.X) Y.trees (.refl _) Y.leaf Y.form.C (.direct (.refl _)) .fresh
def conv (π : Proof Y.form.ops) : Proof Y.ops' :=
  ⟨π.sent, π.fix, π.garbled, π.opening, π.hidden, π.later.m0, π.later.α, π.later.m1, π.later.msgs, π.later.a, π.later.c, π.later.ctr⟩
theorem verify_eq (s π) : (Y.system U).verify s π = Y.ops'.verify s (Y.conv π) := by
  refine verify_congr Y.grow (O := Y.form.ops) (σ := (s, π.sent)) (σ' := (s, π.sent)) rfl rfl rfl rfl rfl rfl ?_ (fun i j x => ?_)
    (fun _ _ _ => via_call ..) fun a q => ?_
  · refine (whole_regrow ..).trans (.trans ?_ (whole_regrow ..).symm)
    congr 2
  · refine (via_call ..).trans (.trans ?_ (Common.via_map ..).symm)
    rw [via_all]; rfl
  · exact (running_congr (X := Y.form.X) (f' := fun c => call (R := Y.Ans) (.inr c)) _ (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) s _ a q π.later).trans
      (Chain.accepts_via Y.form.C (fun c => call (R := Y.Ans) (.inr c)) s (s, π.sent) a q (Y.conv π).later).symm
theorem brief' (s π) : NoDraw (Y.ops'.verify s π) ∧ Law.Calls Qrom.all (Y.ops'.verify s π) ((Y.b + 2) * Y.nv') := by
  let π' : Proof Y.form.ops := ⟨π.sent, π.fix, π.garbled, π.opening, π.hidden, π.later.m0, π.later.α, π.later.m1, π.later.msgs,
    π.later.a, π.later.c, π.later.ctr⟩
  have e : ((Y.system (itself F L)).verify s π') = Y.ops'.verify s π := Y.verify_eq _ s π'
  exact e ▸ Y.verify_brief _ s π'
theorem qsound (p : Sized F) (f : Fit F L) : Y.ops'.QSound (Core.beside (cipher F) (.random Pt.law)) L.doom fun q d h =>
    Core.work q d (h + ((Y.b + 2) * Y.nv' : ℕ) + Y.nv') * max (roundErr Y.form.S Y.form.z (card F.G.Chal) (2 / card F.G.K)) (1 / card F.Seed) :=
  leaves_short (S := Y.form.S) (z := Y.form.z) (N := F.P) (NO := F.Seed × F.Seed) Y.trees (.refl _) Y.leaf (.direct (.refl _)) .fresh
    L.doom (Equiv.prodComm _ _).toEmbedding (·.2) (fun x => K.blk (x.2.1, Y.ctr (.inr (x.2.2, if x.1 then 1 else 0)))) (fun x y e => by
      obtain ⟨a, b⟩ := Prod.mk.inj (K.blk.injective e)
      obtain ⟨c, d⟩ := Prod.mk.inj (Sum.inr.inj (Y.ctr.injective b))
      refine Prod.ext ?_ (Prod.ext a c)
      revert d; cases x.1 <;> cases y.1 <;> simp) K.com p.exact.inj (f.graded p) le_rfl
    (fun E σ i j s => by rw [leaf, val_map, val_all, Y.com]; rfl) (.refl _) Y.brief'
theorem sound (p : Sized F) (f : Fit F L) (r : U.Reads) : Sound (Y.system U) (Core.beside (cipher F) (.random Pt.law))
    fun q d h => 3 * Core.work q d (h + ((Y.b + 2) * Y.nv' : ℕ) + Y.nv') / 2 ^ 128 := fun G RG E a B q d h tab cnt => by
  have dooms : U.outer.Dooms L.doom := fun s n _ m _ c x => L.doom_fails s c m x fun t => n (by
    have : ∀ i, ∃ b : F2, algebraMap F2 F.G.K b = (x ∘ .inl) i := fun i => by
      rcases eq_zero_or_one_of_sq_eq_self (f.bits s _ t.1 t.2.1 i) with e | e
      exacts [⟨0, (map_zero _).trans e.symm⟩, ⟨1, (map_one _).trans e.symm⟩]
    choose w hw using this
    obtain ⟨v, -, hv⟩ := r s w (by rwa [show inK _ w = x ∘ .inl from funext hw])
    exact ⟨v, hv⟩)
  let X : Faker Y.ops' := ⟨Unit, Unit, .pure (), fun _ => none, fun _ _ _ => none, fun _ => .pure [], fun c => by cases c <;> exact Classical.arbitrary _,
    fun _ _ => pure (), fun _ _ _ _ => [], fun _ _ _ _ _ => none⟩
  have := (toSystem _ _ _ _ _ _ _ _ X U.outer False 0 _ L.doom _ G RG E a _ q d h dooms tab (cnt.map fun x => (x.1, Y.conv x.2))).1 _ (Y.qsound p f)
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · simp only [System.sound, bind_map_left, verify_eq, Ops.system, Use.outer, id]
    exact congrArg _ (bind_congr fun _ => by erw [if_pos trivial])
  · have s : (card F.Seed : ℝ) = 2 ^ 128 := by exact_mod_cast p.seed
    dsimp only; rw [mul_comm 3, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (max_le (p.round (L := L)) (by rw [s]; norm_num)) (sq_nonneg _)
end Layout
end Vrf.Transparency.Post
