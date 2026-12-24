import Vrf.Symmetric.Sets.Statement.Crate
import Vrf.Symmetric.Sets.Proof.Model
import Vrf.Symmetric.Many.Main
import Vrf.Symmetric.Proof.BytesApart
/-! # The three proofs as one system in the frame -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole Qrom AsconVrf Function Fintype
open Common hiding beside right Block PK
open Cipher (Dg Blk)
variable (In : Type)

theorem finite_common (F : Sets) [Finite F.St] [Finite F.Y] [∀ a, Finite (F.Lane a)] : Finite F.Pt := by
  have : ∀ a, Finite (F.P a).S.Fix := fun _ => (fun S : Shape => (inferInstance : Finite S.Fix)) _
  let f : (F.I × F.St) ⊕ (Dg × Blk) ⊕ (Σ a, F.Lane a) ⊕ (Dg × (Fin 8 → Dg) × Σ a, F.Y × (F.P a).S.Fix × ((F.P a).G.E → Bits (F.P a).S.Mask)) ⊕
      (Dg × (Fin 4 → Blk) × (Fin 4 → Blk)) ⊕ (Dg × (Fin F.dm → Blk) × Blk) ⊕ (Dg × Fin (2 ^ 32)) → F.Pt := fun
    | .inl s => .salt s.1 s.2 | .inr (.inl x) => .coins x.1 x.2 | .inr (.inr (.inl x)) => .lane x.1 x.2
    | .inr (.inr (.inr (.inl x))) => .first x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    | .inr (.inr (.inr (.inr (.inl x)))) => .second x.1 x.2.1 x.2.2
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .third x.1 x.2.1 x.2.2
    | .inr (.inr (.inr (.inr (.inr (.inr x))))) => .delta x.1 x.2
  have : Finite (Dg × (Fin 8 → Dg) × Σ a, F.Y × (F.P a).S.Fix × ((F.P a).G.E → Bits (F.P a).S.Mask)) := inferInstance
  have : Finite ((Dg × (Fin 4 → Blk) × (Fin 4 → Blk)) ⊕ (Dg × (Fin F.dm → Blk) × Blk) ⊕ (Dg × Fin (2 ^ 32))) := inferInstance
  refine Finite.of_surjective f fun z => ?_
  cases z with
  | salt a s => exact ⟨.inl (a, s), rfl⟩
  | coins a b => exact ⟨.inr (.inl (a, b)), rfl⟩
  | lane a x => exact ⟨.inr (.inr (.inl ⟨a, x⟩)), rfl⟩
  | first a b s c d e => exact ⟨.inr (.inr (.inr (.inl (a, b, ⟨s, c, d, e⟩)))), rfl⟩
  | second a b c => exact ⟨.inr (.inr (.inr (.inr (.inl (a, b, c))))), rfl⟩
  | third a b c => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (a, b, c)))))), rfl⟩
  | delta a b => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (a, b)))))), rfl⟩
theorem stuck_le (P : Cipher.Params) (hc : 2 ≤ card P.G.Chal) (lo : 2 ^ 41 ≤ P.thr) (hi : P.thr ≤ 2 ^ 64) : (Cipher.faker P).stuck ≤ 1 / 2 ^ 128 := by
  have pos : 0 < P.thr := by omega
  have c : (2 : ℝ) ≤ card P.G.Chal := by exact_mod_cast hc
  have l : (2 : ℝ) ^ 41 ≤ P.thr := by exact_mod_cast lo
  have u : (P.thr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  have c1 : 1 / (card P.G.Chal : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two c
  have c0 : 0 ≤ 1 / (card P.G.Chal : ℝ) := by positivity
  exact (Cipher.stuck_le P hi pos _ rfl).trans (Cipher.pow_small (by clear hc lo hi pos; nlinarith) (by clear hc lo hi pos; nlinarith) _ rfl)
theorem stuck_small (s : Size) : (Cipher.faker (P s In)).stuck ≤ 1 / 2 ^ 128 := by
  obtain ⟨-, -, -, ch, -, hi, -⟩ := AsconVrf.sets In (setting s) (setting_crate s) (setting_wired s)
  refine stuck_le _ (le_of_le_of_eq (Nat.le_self_pow (fun e => ?_) 2) ch.symm) (crate_sizes In (setting s) (setting_crate s)).2.2 hi
  have := (s.bounds Unit).2.2.1
  exact absurd (show s.b = 0 from e) (by omega)
theorem sets_ok [Finite In] : (sets In).Ok (2 ^ 10) (nvAll In) (1 / 2 ^ 128) := by
  have : Finite (St In) := Finite.of_injective (fun s => (s.pk, s.x, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  refine ⟨finite_common _, fun s c => ⟨fun k => bitAt (put 16 (chalAt s) c) k.val, funext fun q => ?_⟩, fun s => params_ok s In, size_exact,
    fun s => (constraints In s.G.K).2.1, fun s => (crate_sizes In (setting s) (setting_crate s)).1,
    fun s => Finset.le_sup (f := fun s => Cipher.nvHide (P s In)) (Finset.mem_univ s), stuck_small In⟩
  have := chalAt_lt s q
  have := (s.bounds Unit).2.2.2.1
  exact (dif_pos (chalAt_lt s q)).trans (bitAt_put (chalAt_injective s) c q (by omega))

/-! ## Names -/
def ptSubjects : Subjects (Sets.Pt.Ans (F := sets In)) (St In) where
  get | .salt _ t => some t | _ => none
  put | .salt s _, t => .salt s t | z, _ => z
  back | .salt .., _ | .coins .., _ | .lane .., _ | .first .., _ | .second .., _ | .third .., _ | .delta .., _ => id
  get_put z s s' h := by cases z <;> simp_all
  put_put z s s' h := by cases z <;> simp_all
variable {G : Type} {RG : G → Type}
def ptsLast : (c : G ⊕ (sets In).Z) → Prog ((G ⊕ Cipher.Aes) ⊕ (sets In).Pt) (Two (Two RG Cipher.AesAns) Sets.Pt.Ans) (Two RG (sets In).V c)
  | .inl g => call (R := Two (Two RG Cipher.AesAns) Sets.Pt.Ans) (.inl (.inl g))
  | .inr (.inl z) => call (R := Two (Two RG Cipher.AesAns) Sets.Pt.Ans) (.inr z)
  | .inr (.inr c) => call (R := Two (Two RG Cipher.AesAns) Sets.Pt.Ans) (.inl (.inr c))
theorem via_ptsLast (E : Env G RG) : Via (beside E (sets In).ideal) (beside (beside E ciphers) (.random fun z : (sets In).Pt => unif z.Ans)) (ptsLast In) :=
  ((Via.swap.onRight' E).trans Via.unassoc).congr fun c => by
    rcases c with g | z | c <;> simp only [Via.onRight, Proof.swap, Core.right, via_call] <;> rfl
theorem whole_ciphers : Whole ciphers := Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..)
theorem joint_loose {E : Env G RG} (hW : Whole E) : (jointSubjects In).Loose (Sum.elim (fun _ => false) Sum.isLeft) (beside E (sets In).ideal) := by
  refine ⟨fun c h => by rcases c with c | c | c; exacts [h, rfl, absurd h (by simp [Subjects.holds, jointSubjects])], fun α β p σ k c n inv => ?_⟩
  rw [via_ptsLast, via_ptsLast, via_bind, via_bind]
  have hc : Law.Calls Sum.isRight (p.via (ptsLast In)) 0 := by
    simpa only [one_mul] using Hop.calls_via (k := 1) (c' := Sum.isRight) (r := ptsLast In) c fun
      | .inl _ => Hop.calls_call _ le_rfl | .inr (.inl _) => Hop.calls_call _ le_rfl | .inr (.inr _) => Hop.calls_call _ le_rfl
  refine (loose_beside (Proof.whole_tabled (Proof.whole_beside hW whole_ciphers) _) hc
    fun a g => (ptSubjects In).via (tabled_fixed g) (fun z s => by cases z <;> exact PMF.map_id _) (σ := fun s => left (σ a s))
      (fun s => Hop.noDraw_via (n a s) fun _ => Hop.noDraw_call _) fun g => by simpa only [left, val_via] using inv a _).trans ?_
  refine congrArg _ (bind_congr fun a => ?_)
  rw [via_via, via_via]
  refine congrArg (Prog.via · _) (funext fun c => ?_)
  rcases c with c | c | c
  · rfl
  · cases c <;> simp only [ptsLast, via_call, Subjects.world, Subjects.relay, ptSubjects, jointSubjects, Option.elim, via_bind, id_map,
      left, via_via]
  · rfl
theorem via_allD {Z Q ι : Type} {V : Z → Type} {R : Q → Type} {β : ι → Type} [Fintype ι] (f : (i : ι) → Prog Z V (β i)) (h : (z : Z) → Prog Q R (V z)) :
    (allD f).via h = allD fun i => (f i).via h := by
  have go (l : List ι) : (allD.go f l).via h = allD.go (fun i => (f i).via h) l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [allD.go, via_bind, via_pure, ih]
  rw [allD, via_map, go]; rfl
theorem map_allD {Z ι : Type} {V : Z → Type} {β γ : ι → Type} [Fintype ι] (f : (i : ι) → Prog Z V (β i)) (g : (i : ι) → β i → γ i) :
    (allD fun i => g i <$> f i) = (fun v i => g i (v i)) <$> allD f := by
  have go (l : List ι) : allD.go (fun i => g i <$> f i) l = (fun v i h => g i (v i h)) <$> allD.go f l := by
    induction l with
    | nil => exact congrArg Prog.ret (funext₂ fun _ h => nomatch h)
    | cons a l ih =>
      simp only [allD.go, ih, bind_map_left, _root_.map_bind, map_pure]
      refine bind_congr fun x => bind_congr fun v => congrArg pure (funext₂ fun i h => ?_)
      split_ifs with e
      · subst e; rfl
      · rfl
  rw [allD, go, allD, Functor.map_map, Functor.map_map]
theorem piece_renamed (s : Size) (σ : St In → St In) (t w) (h : σ t.name = t) :
    (bare In s t w).via ((jointSubjects In).relay (fun s => pure (σ s)) call) =
      Option.map dress <$> Sets.inSet (F := sets In) s ((Cipher.ops _).prove (t, (), fun _ _ => ()) w) := by
  have e (z : Cipher.Z (P s In)) (hz : salty z = false) : (Sets.reading (F := sets In) s z <$> call (Sets.spot (F := sets In) s z)).via
      ((jointSubjects In).relay (fun s => pure (σ s)) call) = Sets.reading (F := sets In) s z <$> call (Sets.spot (F := sets In) s z) := by
    rcases z with z | z
    · cases z <;> first | rfl | cases hz
    · rfl
  have := prove_via cipher_blind e (n := Stmt.name) (n' := id) (x := (t, (), fun _ _ => ())) (cipher_sees e rfl
    (congrArg (fun t => id <$> call (R := (sets In).V) (.inl (.salt s t))) h)) w
  refine (via_via ..).trans (.trans ?_ (congrArg (Option.map recast <$> ·) this))
  rw [Functor.map_map]; exact (id_map _).symm.trans (congrArg (· <$> _) (funext fun | none => rfl | some _ => rfl))
theorem joint_renames (t : ℕ) : (jointFrame In).Renames (jointSystem In) ((sets In).system t) (jointSubjects In) (dressAll In) := fun σ s w h => by
  simp only [jointSystem, Sets.system, via_map, via_allD, piece_renamed In _ σ s w h, Functor.map_map]
  exact (congrArg (some <$> ·) (map_allD _ fun _ => Option.map dress)).trans (Functor.map_map ..)

/-! ## Code that reads the keys' hashes and the ciphers alone -/
def onCiphers (z : (Math.Bits 256 × Bool × Math.Bits 128) ⊕ Empty) : Prog Cipher.Aes Cipher.AesAns (Aes256 z) :=
  z.rec (fun c => call (R := Cipher.AesAns) (.inr c)) (·.elim)
variable {In} in
theorem run_lift {H α : Type} {A : H → Type} {e : (z : _) → Prog (H ⊕ Cipher.Aes) (Two A Cipher.AesAns) (Aes256 z)}
    (he : ∀ z, e z = right (onCiphers z)) (p : expand.Run (fun _ : PK × In => Block) α) :
    run e p = (run onCiphers p).via (Via.onRight fun x => call (R := Two A Cipher.AesAns) (.inr x)) := by
  simp only [run, via_via]
  refine congrArg (Prog.via · _) (funext fun z => ?_)
  cases z <;> simp only [left, Core.right, via_call, via_via, Via.onRight, he]
theorem shared_eq (P : Cipher.Params) : ∀ z, shared P z = right (onCiphers z) | .inl _ => (via_call ..).symm | .inr e => e.elim
theorem common_eq : ∀ z, common In z = right (onCiphers z) | .inl _ => (via_call ..).symm | .inr e => e.elim
def twins {Z : Type} {V : Z → Type} (e : (z : _) → Prog Z V (Aes256 z)) (m : ℕ) : Nizk.World (AsconVrf.Ans expand In) V Prop :=
  (fun y : (Fin m → PK) × (Fin m → Keys.Key) => (∃ _ : Fin m, ¬ True) ∨ ¬ Injective y.1) <$>
    (fun y : Fin m → PK × Keys.Key => (fun i => (y i).1, fun i => (y i).2)) <$> each m fun _ => do
      let s ← sample (unif _); let k ← sample (unif Keys.Key); (·, k) <$> run e (expand.commit _ s k)
theorem twins_lift {H : Type} {A : H → Type} (E : Env H A) (e) (he : ∀ z, e z = right (onCiphers z)) (m) :
    (beside (.random (law expand In)) (beside E ciphers)).Pr (twins In e m) = (beside (.random (law expand In)) ciphers).Pr (twins In onCiphers m) := by
  refine Eq.symm ((((Via.right (E := E) (E' := ciphers)).onRight' _).pr _).trans (congrArg _ ?_))
  simp only [twins, via_map, via_each, via_bind, via_sample, run_lift he]
theorem joint_flawed (m : ℕ) : (jointFrame In).keyed.flawed m (fun _ => True) (jointWorld In) ≤ twinErr m := by
  have a : (jointFrame In).keyed.flawed m (fun _ => True) (jointWorld In) = (jointWorld In).Pr (twins In (common In) m) := rfl
  have b : (aesFrame In (P .fast In)).keyed.flawed m (fun _ => True) (aesWorld In (setting .fast)) =
    (aesWorld In (setting .fast)).Pr (twins In (shared _) m) := rfl
  exact (a.trans ((twins_lift In _ _ (common_eq In) m).trans ((twins_lift In _ _ (shared_eq _) m).symm.trans b.symm))).trans_le
    ((ManyIdeal.Main.flawed In m).1 (setting .fast))
theorem joint_fat : fat expand In (common In) (sets In).ideal ≤ 1 / 2 ^ 234 := by
  refine le_of_eq_of_le ?_ ((Ideal.Main.thin In).2 (P .fast In))
  have key {H : Type} {A : H → Type} (E : Env H A) (e) (he : ∀ z, e z = right (onCiphers z)) :
      fat expand In e (beside E ciphers) = fat expand In onCiphers ciphers := by
    refine Eq.symm ((((Via.right (E := E) (E' := ciphers)).onRight' _).pr _).trans (congrArg _ ?_))
    simp only [via_bind, via_sample, via_pure, run_lift he]
  exact (key _ _ (common_eq In)).trans (key _ _ (shared_eq _)).symm
attribute [local irreducible] Law.Calls in
theorem common_calls (o : (sets In).Z → Bool) (j : ℕ) (h : ∀ c, (o (.inr (.inr c))).toNat ≤ j) (d) :
    Law.Calls o ((expand.x₁ d).via (common In)) (320 * j) := by
  have (n : ℕ) (c : Fin n → _) : Law.Calls o ((each n fun i => left (call (R := fun _ : Math.Bits 256 × Bool × Math.Bits 128 => Math.Bits 128)
      (d, true, c i))).via (common In)) (n * j) := by
    rw [via_each]; exact Hop.calls_each fun _ => Hop.calls_call _ (h _)
  exact via_map (common In) _ _ ▸ Law.calls_map.2 (this 320 _)
theorem whole_sets : Whole (sets In).ideal := Proof.whole_beside (Proof.whole_random _) whole_ciphers
theorem whole_joint : Whole (jointWorld In) := Proof.whole_beside (Proof.whole_random _) (whole_sets In)
theorem card_size : card Size = 3 := Finset.card_eq_three.2 ⟨.recommended, .fast, .slow, nofun, nofun, nofun, rfl⟩
theorem joint_once (t : ℕ) (g s w) : ∃ π, fixed g (((sets In).system t).prove s w) = .pure π :=
  ⟨_, fixed_eq_val g (noDraw_map _ (noDraw_allD fun a => Sets.noDraw_on (F := sets In) a (Cipher.noDraw_prove (P := (sets In).P a) _ w)))⟩
theorem joint_quiet (t : ℕ) : (jointFrame In).Quiet ((sets In).system t) (sets In).wary := by
  have a := common_calls In
  refine ⟨fun z => !(z matches .inr (.inr _)), fun z hz => ?_, keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl),
      read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl)⟩
  rcases z with z | z | z
  refine absurd rfl hz
  refine absurd rfl hz
  refine ⟨rfl, fun u v => (congrArg (List.take _) (List.flatMap_eq_nil_iff.2 fun y _ => List.flatMap_eq_nil_iff.2 fun x _ => ?_)).trans List.take_nil⟩
  cases x.2 <;> rfl
theorem joint_honest (t : ℕ) : (jointFrame In).Honest ((sets In).system t) fun _ => True :=
  honest _ _ _ _ _ _ _ (fun _ _ _ h _ => holds_witness h) fun _ => rfl
theorem joint_slack (H : SetsHide) [Finite In] {ν} (hν : 0 < ν) (B q n) (f : Nizk.Asker.Fits B q n) :
    ((sets In).system (2 * ν)).slack (jointWorld In) ((sets In).wary.run B) ≤ setsErr (2 ^ 10) (nvAll In) (1 / 2 ^ 128) ν q (n * 3) := by
  have := H (sets In) _ _ _ ν (sets_ok In) hν _ _ (.random (law expand In)) B q n f
  rwa [show card (sets In).I = 3 from card_size] at this
theorem joint_secret (H : SetsHide) [Finite In] (m ν : ℕ) (hν : 0 < ν) (A : (Many.users (jointFrame In) m (jointSystem In) Dg).Tester) (q n)
    (hA : Spends A q n) : (Many.users (jointFrame In) m (jointSystem In) Dg).pseudorandom (beside (jointWorld In) (.random fun _ => unif Dg))
      (fun _ => unif Dg) A ≤ setsErr (2 ^ 10) (nvAll In) (1 / 2 ^ 128) ν (q + m * 1920) (n * 3) + (jointFrame In).keyed.listingAny m (jointWorld In)
        (Many.reduction (jointFrame In) m ((sets In).system (2 * ν)) (jointSystem In) (jointSubjects In) (dressAll In) (sets In).wary True 0 (unif Dg) A) +
      twinErr m := by
  have a := common_calls In
  exact (Many.hidden _ _ _ _ _ _ _ _ (jointFrame In) _ _ (jointSystem In) ((sets In).system (2 * ν)) (jointSubjects In) (dressAll In) m (jointWorld In) _
    (sets In).wary (fun _ => True) True (0 : Block) (fun q n => setsErr (2 ^ 10) (nvAll In) (1 / 2 ^ 128) ν q (n * 3))
    (steady_of_tabled (Proof.whole_tabled (whole_joint In) _)) (joint_loose In (Proof.whole_random _)) (joint_renames In _)
    (keygen_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl))
    (read_calls (j := 320 * 0) (a _ 0 fun _ => le_rfl) (a _ 0 fun _ => le_rfl)) (joint_honest In _) (joint_quiet In _) (fun _ => rfl)
    (fun s s' h => by cases h; exact ⟨rfl, rfl⟩) (fun _ => joint_once In _) (absurd trivial) (joint_slack In H hν) _ (unif Dg) A q n 640 640
    (isRight_eq ▸ keygen_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl))
    (isRight_eq ▸ read_calls (a _ 1 fun _ => le_rfl) (a _ 1 fun _ => le_rfl)) hA.1 hA.2).trans (add_le_add_right (joint_flawed In m) _)
end Vrf.Symmetric.Coded
