import Vrf.Symmetric.Sets.Proof.Relay
import Vrf.Symmetric.Sets.Proof.Strings
import Vrf.Symmetric.Sets.Proof.Hide
/-! # The crate under its three sets -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole Qrom AsconVrf Function Fintype
open Common hiding beside right Block PK
open Cipher (Dg Blk)
open Vrf.Ascon
variable {In : Type} (bytes : In → Bytes) (s : Size)

/-- A point of the set s as a common point. -/
def emb : (z : Point s In) → Prog (Joint In) (Joint.Ans In) (z.Ans s)
  | .inl (.inl z) => call (R := Joint.Ans In) (.inl (.inl z))
  | .inl (.inr z) => Sets.reading (F := sets In) s z <$> call (R := Joint.Ans In) (.inl (.inr (Sets.spot (F := sets In) s z)))
  | .inr z => call (R := Joint.Ans In) (.inr z)
theorem layer_emb (z : Point s In) : (layer s bytes z).via (trim s) = (emb s z).via (writingAll bytes).layer := by
  have k {n} (a : Fin n → Math.Gf 128) : a = toK ∘ toK.symm ∘ a := funext fun i => (toK.apply_symm_apply _).symm
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | ⟨h, α, β⟩ | ⟨h, a, a0⟩ | _) | _) | ⟨⟨_, _⟩, _⟩
  iterate 8 rfl
  · let f (x y : Fin 4 → Math.Gf 128) : Prog Raw Wide Dg := call (R := Wide) (.inl (.inl (.two, str h ++ elements x ++ elements y)))
    exact (congrArg₂ f (k α) (k β) :)
  · let f (x : Fin 8 → Math.Gf 128) (y : Math.Gf 128) : Prog Raw Wide Dg :=
      call (R := Wide) (.inl (.inl (.three, str h ++ elements (x ∘ Fin.rev) ++ elements ![y])))
    exact (congrArg₂ f (k a) (toK.apply_symm_apply a0).symm :)
  iterate 3 rfl
theorem through {α} (p : Prog _ (Point.Ans s (In := In)) α) : (p.via (layer s bytes)).via (trim s) = (p.via (emb s)).via (writingAll bytes).layer := by
  rw [via_via, via_via]; exact congrArg (Prog.via · p) (funext (layer_emb bytes s))
theorem emb_left {α} (p : Prog _ (AsconVrf.Ans expand In) α) : (left (left p)).via (emb s) = left (left p) := by
  simp only [left, via_via, via_call, emb]
theorem emb_run {α} (p : expand.Run (fun _ : PK × In => Block) α) : (left (run (shared (P s In)) p)).via (emb s) = left (run (common In) p) := by
  simp only [left, run, via_via]
  refine congrArg (Prog.via · p) (funext fun z => ?_)
  rcases z with z | c | c
  exacts [rfl, rfl, c.elim]
theorem emb_own {α} (p : Prog _ (Cipher.V (P s In)) α) : (left (Nizk.own p)).via (emb s) = left (Nizk.own (Sets.inSet (F := sets In) s p)) := by
  refine ((congrArg _ (via_via ..)).trans (via_via ..)).trans (.trans (congrArg (Prog.via · p) (funext fun z => ?_))
    ((congrArg _ (via_via ..)).trans (via_via ..)).symm)
  rfl
theorem left_bind {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (p : Prog Q R α) (f : α → Prog Q R β) :
    left (R' := R') (p >>= f) = left p >>= fun a => left (f a) := via_bind ..
theorem emb_keygen : (crate In (setting s)).keygen.via (emb s) = (typedAny In).keygen :=
  congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.draw _) (funext fun _ =>
    ((congrArg _ (via_map ..)).trans (via_map ..)).trans ((congrArg _ (emb_run s _)).trans (via_map ..).symm)))
theorem emb_eval (pk k x) : ((crate In (setting s)).eval pk k x).via (emb s) = (typedAny In).eval pk k x := rfl
theorem emb_prove (pk k x) : Prod.map (Prod.map (Option.map (Sigma.mk s)) id) id <$> ((crate In (setting s)).prove pk k x ()).via (emb s) =
    (typedAny In).prove pk k x s := by
  refine congrArg (Prog.ask _) (funext fun h => ?_)
  change _ <$> Prog.via (emb s) (left (((run _ _ >>= fun _ => _) >>= fun _ => _))) = left ((run _ _ >>= fun _ => _) >>= fun _ => _)
  simp only [left_bind, via_bind, emb_run, _root_.map_bind, LawfulMonad.bind_assoc]
  refine bind_congr fun d => congrArg (Prog.ask _) (funext fun h' => ?_)
  let t : St In := ⟨pk, x, fn k h, d, h', ()⟩
  refine (congrArg (· >>= fun a => pure (((Option.map (fn k h, ·) a).map (Sigma.mk (β := fun s => Proof s In) s), ()), k))
    (emb_own s ((aesSystem (P s In) Stmt.name 0).prove t (witness t k)))).trans (bind_congr (x := left (Nizk.own (piece In s t (witness t k)))) fun π => ?_)
  cases π <;> rfl
theorem emb_bind {α β} {p : Nizk.World _ (Cipher.V (P s In)) α} {p' : Nizk.World _ (sets In).V α} {f : α → _} {f' : α → Nizk.World _ _ β}
    (h : (left p).via (emb s) = left p') (h' : ∀ a, (left (f a)).via (emb s) = left (f' a)) : (left (p >>= f)).via (emb s) = left (p' >>= f') := by
  rw [left_bind, left_bind, via_bind, h]; exact bind_congr h'
theorem emb_stmt (pk x y) : (left ((aesFrame In (P s In)).stmt pk x y)).via (emb s) = left ((jointFrame In).stmt pk x y) :=
  emb_bind s (emb_run s _) fun _ => rfl
theorem emb_outer (j : PK × In) {v : Nizk.World _ (Cipher.V (P s In)) (Option Block)} {v' : Nizk.World _ (sets In).V _} (h : (left v).via (emb s) = left v') :
    (Core.outer Dg (pure j) v).via (emb s) = Core.outer Dg (pure j) v' :=
  (via_bind ..).trans ((congrArg (· >>= _) h).trans (bind_congr fun | none => rfl | some _ => rfl))
theorem emb_verify (pk x π) : ((crate In (setting s)).verify pk x π).via (emb s) = (typedAny In).verify pk x ⟨s, π⟩ :=
  emb_outer s _ (emb_bind s (emb_stmt s ..) fun _ => emb_bind s (emb_own s _) fun _ => rfl)
theorem code_verify (pk x π) : (anyScheme bytes).verify pk x π = (writingAll bytes).scheme.verify pk x π := by
  obtain ⟨s, π⟩ := π
  change Prog.via (trim s) ((decode s In π).elim _ _) = ((decode s In π).map _).elim _ _
  cases decode s In π
  exacts [rfl, (via_map ..).trans (congrArg _ ((through bytes s _).trans (congrArg _ (emb_verify s ..))))]
theorem code_keygen : (scheme s bytes).keygen.via (trim s) = (writingAll bytes).scheme.keygen :=
  (via_map ..).trans (congrArg _ ((through bytes s _).trans (congrArg _ (emb_keygen s))))
theorem code_eval (pk k x) : ((scheme s bytes).eval pk k x).via (trim s) = (writingAll bytes).scheme.eval pk k x :=
  (via_map ..).trans (congrArg _ ((through bytes s _).trans (congrArg _ (emb_eval s ..))))
theorem code_prove (pk k x) : (anyScheme bytes).prove pk k x s = (writingAll bytes).scheme.prove pk k x s := by
  have a := through bytes s ((crate In (setting s)).prove (keyAt pk) k x ())
  have b := emb_prove s (keyAt pk) k x
  change _ <$> Prog.via (trim s) (_ <$> Prog.via (layer s bytes) ((crate In (setting s)).prove (keyAt pk) k x ())) =
    _ <$> Prog.via (writingAll bytes).layer ((typedAny In).prove (keyAt pk) k x s)
  rw [← b, via_map]
  refine (congrArg _ ((via_map ..).trans (congrArg _ a))).trans ?_
  refine (Functor.map_map ..).trans (.trans ?_ (Functor.map_map ..).symm)
  exact congrArg (· <$> _) (funext fun ⟨⟨π, _⟩, _⟩ => by cases π <;> rfl)
theorem sameKeys : SameKeys := fun _ bytes s => ⟨(code_keygen bytes .fast).trans (code_keygen bytes s).symm,
  fun _ _ _ => (code_eval bytes .fast ..).trans (code_eval bytes s ..).symm⟩
theorem pr_congr {Q : Type} {R : Q → Type} {PK In Out Pf SK Aux Leak : Type} {v v' kg kg' ev ev' pr pr'} (d : v = v') (a : kg = kg') (b : ev = ev') (c : pr = pr')
    (U E μ A) : ((Scheme.mk (Q := Q) (R := R) ⟨PK, In, Out, Pf, v⟩ SK Aux Leak kg ev pr).system U).pseudorandom E μ A =
      ((Scheme.mk ⟨PK, In, Out, Pf, v'⟩ SK Aux Leak kg' ev' pr').system U).pseudorandom E μ A := by subst a b c d; rfl
variable {bytes} (hb : bytes.Injective) (m : ℕ)
include hb
theorem strung (A : (onStrings bytes m).Tester) : let B := (relay In m).run ((typer bytes m).run A)
    (onStrings bytes m).pseudorandom wideWorld (fun _ => (unif Dg).map str) A =
      (jointUsers In m).pseudorandom (beside (jointWorld In) (.random fun _ => unif Dg)) (fun _ => unif Dg) B ∧
    (∀ (o : _ → Bool) q, (∀ c, o (.inr c) = false) → (∀ k, Law.Calls Sum.isLeft (A k) q) → ∀ k, Law.Calls o (B k) q) ∧
    (∀ n, (∀ k, Law.Calls onRequest (A k) n) → ∀ k, Law.Calls onRequest (B k) n) ∧
    ∀ n, (∀ k, Law.Calls onChallenge (A k) n) → ∀ k, Law.Calls onChallenge (B k) n := by
  have t := Normal.tabled_beside (Proof.whole_tabled (whole_joint In) Qrom.all) fun _ : (PK × In) × Block => unif Dg
  obtain ⟨e, c, r⟩ := (written _ _ _ _ _ _ _ _ _ _ _ _ (faithfulAll hb) t (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _) whole_ciphers) _)).2.2
    ((typedAny In).lasting m false true) (fun _ => unif Dg) A
  refine ⟨(pr_congr (funext₃ (code_verify bytes)) (code_keygen bytes .fast) (funext₃ (code_eval bytes .fast)) (funext₃ fun pk k x => funext fun s => code_prove bytes s pk k x) ..).trans
    (e.trans (relay_eq In m (steady_of_tabled t) _ _)), fun o q ho h => relay_calls In m (fun _ _ => rfl) (by simp [ho]) (by simp [ho]) (c q h),
    fun n h => relay_calls In m (o := Sum.elim (fun _ => false) Sum.isLeft) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ _ => rfl)
      (fun _ h => absurd h Bool.false_ne_true) (r Sum.isLeft n fun k => lawCalls_less (h k) ?_),
    fun n h => relay_calls In m (o := Sum.elim (fun _ => false) Sum.isRight) (fun _ h => absurd h Bool.false_ne_true)
      (fun _ _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl) (r Sum.isRight n fun k => lawCalls_less (h k) ?_)⟩
  · exact fun | .inr (.inl _), _ => rfl
  · exact fun | .inr (.inr _), _ => rfl
omit hb
theorem allSecret : AllSecret := fun In _ bytes m ν hb hν A q n hq hn =>
  have s := strung hb m A
  s.1.trans_le (joint_secret In Sets.setsHide m ν hν _ q n ⟨s.2.1 _ q (fun _ => rfl) hq, s.2.2.1 n hn⟩)
theorem audit_calls {F : Sets} {κ v ρ} (ok : F.Ok κ v ρ) (t π) : Law.Calls (fun _ => true) (F.wary.audit t π) (card F.I * v) := by
  refine Law.calls_map.2 (Law.calls_map.2 (Hop.calls_each fun i => ?_))
  generalize (Fintype.equivFin F.I).symm i = a
  dsimp only
  cases π a
  · trivial
  · exact Sets.calls_on a (o := fun _ => true) (Law.calls_mono (Cipher.calls_verify (P := F.P a) t _) (ok.calls a))
theorem allBridge : AllBridge := fun In _ bytes m ν hb hν A h q n l hh hq hn hl => by
  have hd (m : Bool × Block) (r : Block) : r ∈ (unif Block).support := PMF.mem_support_uniformOfFintype r
  have e (d : (a : Bool × Block) → PMF Block) (k) : drawn d ((passing _ (relay In m)).run ((passingLayer _ (typer bytes m)).run A) k) =
      (relay In m).run ((typer bytes m).run fun i => drawn d (A i)) k :=
    (drawn_passing ..).trans (congrArg (fun B => (relay In m).run B k) (funext fun i => drawn_layer ..))
  have s := strung hb m fun i => drawn (fun _ => unif Block) (A i)
  have c (o) (ho) (k) := calls_of_drawn hd (e _ k ▸ s.2.1 o q ho (fun k => calls_drawn _ (hq k)) k)
  refine ⟨(allSecret In bytes m ν hb hν _ q n (fun k => calls_drawn _ (hq k)) fun k => calls_drawn _ (hn k)).trans_eq
    (congrArg (_ + · + _) ((congrArg (fun B => Keyed.listingAny _ m _ (Many.reduction _ m _ _ _ _ _ _ _ _ B)) (funext (e _)).symm).trans
      (Many.at_ascon _ _ _ _ _ _ ManyIdeal.Main.atAscon _).symm)),
    (Many.ideal_bound _ _ _ _ _ _ ManyIdeal.Main.asconListing128 (whole_sets In) (joint_fat In) (v := q) (q := q) (g := q) (b := 640) (j := 1)
      (t := 2 * ν) (na := 3 * nvAll In) ⟨passing_calls _ (layer_calls _ hh), c _ fun _ => rfl, c _ fun _ => rfl,
        fun k => calls_of_drawn hd (e _ k ▸ s.2.2.1 n (fun k => calls_drawn _ (hn k)) k),
        fun k => calls_of_drawn hd (e _ k ▸ s.2.2.2 l (fun k => calls_drawn _ (hl k)) k), c _ fun _ => rfl⟩
      (isRight_eq ▸ read_calls (common_calls In _ 1 fun _ => le_rfl) (common_calls In _ 1 fun _ => le_rfl)) (fun z => ?_)
      (fun _ _ => List.length_take_le ..) fun t π => ?_).trans_eq (by congr 1 <;> ring)⟩
  · rcases z with z | z; (cases z <;> simp [Sets.wary]); simp [Sets.wary]
  · exact Law.calls_mono (audit_calls (sets_ok In) t π) (Nat.mul_le_mul_right _ card_size.le)
theorem allFigure : AllFigure := fun In m ν q n e hν h hm => by
  have tw := Many.twin_le hm
  have v : (10 : ℝ) ^ 5 ≤ nvAll In := by
    exact_mod_cast (crate_sizes In (setting .fast) (setting_crate _)).2.1.trans (Finset.le_sup (f := fun s => Cipher.nvHide (P s In)) (Finset.mem_univ _))
  refine (add_le_add_left ?_ _).trans (add_le_add_right tw _)
  simp only [setsErr]
  have eN : ((q + m * 1920 : ℕ) + 3 * (n * 3 : ℕ) * nvAll In : ℝ) = q + m * 1920 + 9 * n * nvAll In := by push_cast; ring
  rw [eN]
  have N₁ : 3 * ((n * 3 : ℕ) : ℝ) * 10 ^ 5 ≤ q + m * 1920 + 9 * n * nvAll In := by
    rw [← eN]; exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  generalize (q + m * 1920 + 9 * n * nvAll In : ℝ) = N at *
  generalize n * 3 = r at *
  have n' : (r : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  have n0 : (0 : ℝ) ≤ r := by positivity
  have a : (r.choose (ν + 1) : ℝ) * (2 ^ 10 : ℕ) ^ (ν + 1) / (2 ^ 128) ^ ν ≤ e + r / 2 ^ 128 := by
    push_cast
    rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : (r.choose 3 : ℝ) ≤ r ^ 3 / 6 := by
        simpa only [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] using Nat.choose_le_pow_div (α := ℝ) 3 r
      calc _ ≤ (2 ^ 64) ^ 3 / 6 * 1024 ^ (2 + 1) / (2 ^ 128 : ℝ) ^ 2 := by gcongr; exact this.trans (by gcongr)
        _ ≤ _ := le_add_of_le_of_nonneg (by norm_num) (by positivity)
    have : (r.choose 5 : ℝ) ≤ r ^ 5 := by exact_mod_cast Nat.choose_le_pow r 5
    calc _ ≤ r ^ 5 * 1024 ^ (4 + 1) / (2 ^ 128 : ℝ) ^ 4 := by gcongr
      _ = r * r ^ 4 * 1024 ^ (4 + 1) / (2 ^ 128 : ℝ) ^ 4 := by ring
      _ ≤ r * (2 ^ 64) ^ 4 * 1024 ^ (4 + 1) / (2 ^ 128 : ℝ) ^ 4 := by gcongr
      _ ≤ _ := by linarith
  have hν' : (ν : ℝ) ≤ 4 := by rcases hν with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have : (3 * ν * r * (2 ^ 10 : ℕ) : ℝ) ≤ 3 * 4 * r * 2 ^ 10 := by push_cast; norm_num; nlinarith
  have := mul_le_mul_of_nonneg_right n' (show 0 ≤ N by linarith)
  generalize (r.choose (ν + 1) : ℝ) * (2 ^ 10 : ℕ) ^ (ν + 1) / (2 ^ 128) ^ ν = y at a ⊢
  generalize (3 * ν * r * (2 ^ 10 : ℕ) : ℝ) = z at *
  clear eN hν tw
  linarith
end Vrf.Symmetric.Coded
