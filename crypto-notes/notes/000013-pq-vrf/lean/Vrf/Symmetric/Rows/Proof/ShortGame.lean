import Vrf.Symmetric.Rows.Statement.ShortGame
import Vrf.Symmetric.Rows.Proof.Quantum
import Vrf.Symmetric.Rows.Proof.Short
import Vrf.Symmetric.Rows.Proof.Ascon
/-! # The 128-bit form: the calls of the permutation pass to the game of the mode -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Ascon128 Function Fintype
open Common hiding beside right put
open Nizk (rom)
open AsconVrf (Calling full)
variable {In Z : Type} {V : Z → Type}
set_option exponentiation.threshold 600

def computedShort {M α : Type} {RM : M → Type} (p : Prog ((shortBeside In V).Call ⊕ M) (Two (shortBeside In V).Ans RM) α) :
    Prog ((Hash In ⊕ Z) ⊕ M) (Two (Two (fun _ => Block) V) RM) α :=
  p.via fun | .inl (.inl c) => left (call c) | .inl (.inr a) => pure (both Ascon.P a) | .inr m => right (call m)
theorem short_atAscon (E : Env _ (Two (fun _ : Hash In => Block) V)) (ν η B) :
    (shortBeside In V).keyed.telling (beside E (.fixed (both Ascon.P))) ν η B =
      ((short In).frame V).keyed.telling E ν η fun pk => computedShort (B pk) := by
  let C := ((short In).frame V).keyed; let E' := beside E (R' := fun _ : Bool × Block => Block) (.fixed (both Ascon.P))
  have law {α : Type} (p : Prog _ (shortBeside In V).Ans α) : E'.law p = _ := AsconVrf.law_ascon E p
  have key : (shortBeside In V).keyed.keygen.via (Ideal.drop (both Ascon.P)) = C.keygen := rfl
  have val (pk k x) : ((shortBeside In V).keyed.value pk k x).via (Ideal.drop (both Ascon.P)) = C.value pk k x := rfl
  have r : (shortBeside In V).keyed.tested.real E' B = C.tested.real E fun pk => computedShort (B pk) := by
    simp only [System.real, Env.Pr, law, System.bare, Quantum.Code.run, via_bind, via_map, key, via_serve, computedShort, serve_via]
    refine congrArg (fun p => (E.law p True).toReal) (congrArg _ (funext fun y => congrArg₂ _ (congrArg (Prog.serve · _ _) ?_) rfl))
    funext x s
    rcases x with (_ | _) | _ | a | a
    iterate 2 rfl
    · simp only [via_map, val]; rfl
    · exact a.elim
    · rfl
  have i : E'.Pr ((((shortBeside In V).keyed.blank ν).game fun _ => η).run B ()) =
      E.Pr (((C.blank ν).game fun _ => η).run (fun pk => computedShort (B pk)) ()) := by
    rw [Env.Pr, law]
    exact congrArg (fun p => (E.law p True).toReal) (AsconVrf.blank_via (both Ascon.P) _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ν η B)
  exact congrArg₂ (fun a b => |a - b|) r i
theorem short_telling (E : Env Z V) (hE : Whole E) (B : (shortBeside In V).keyed.tested.Player Prop) {q d h q' d' u n}
    (b : Ideal.Mode.Budget B q d h q' d' u n) : let W := work q' d' (u + 2 : ℕ)
    (shortBeside In V).keyed.telling ((shortBeside In V).world (fun _ => unif _) E) (unif _) (unif _) B ≤
      min (Ideal.split q d h n (2 / 2 ^ 128) (1 / 2 ^ 128)) (Ideal.rounds q d h n (2 / 2 ^ 128) (1 / 2 ^ 128)) +
      (n.choose 2 / 2 ^ 192 + W ^ 3 / 2 ^ 384 + W ^ 2 / 2 ^ 320) := by
  intro W
  let M := shortBeside In V
  obtain ⟨ok, -, -, -, rare⟩ := Ideal.Main.short In Z V E
  have N : card M.Key = 2 ^ 128 := card_blk
  have out : Injective M.out := fun a b h => key_inj <| by
    have : Ascon.put 3 (key a) = Ascon.put 3 (key b) := by
      rw [← Ascon.unlin_lin (Ascon.put 3 (key a)), show Ascon.lin (Ascon.put 3 (key a)) = Ascon.lin (Ascon.put 3 (key b)) from h, Ascon.unlin_lin]
    exact Prod.ext (congrFun this 3) (congrFun this 4)
  have fat : M.fat (fun _ => unif _) E 1 = 0 := by
    rw [Ideal.Mode.fat, Env.Pr, LawfulMonad.bind_assoc, Ideal.law_sample_true]
    refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun pk _ => ?_)))
    show Env.law _ (pure _) True ≤ 0
    rw [Env.law_pure, ← mean_ind_true, mean_pure, ind_neg]
    rintro ⟨x, hx⟩
    exact absurd ((Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb => out (sub_right_injective (ha.trans hb.symm))) (not_le.2 hx)
  have := Ideal.Main.telling _ _ _ _ _ M (fun _ => unif _) E 2 1 (2 / 2 ^ 128) (1 / 2 ^ 128)
    ⟨ok.inn.comp key_inj, ok.inputs, ok.seeds, ok.hashes, fun _ => ⟨trivial, trivial⟩, fun g s k => ok.onto g s (key k),
      fun g P s k => ok.commits g P s (key k)⟩ hE
    ⟨by norm_num, by rw [N]; norm_num, by rw [N, (AddMonoidHom.ker_eq_bot_iff _).2 out]; norm_num⟩
    (fun g => (Qrom.Modes.set_le _ (k := 1) (by simp [M])).trans (by rw [N]; norm_num)) B q d h q' d' u n b
  rw [fat, add_zero] at this
  refine this.trans (add_le_add le_rfl ?_)
  have r : (Nat.card M.out.range : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 192 := by
    have := Nat.card_le_card_of_surjective _ M.out.rangeRestrict_surjective
    rw [Nat.card_eq_fintype_card (α := M.Key), N] at this
    exact (div_le_div_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 128 by exact_mod_cast this) (by positivity)).trans (by norm_num)
  have cx : card M.X = 2 ^ 320 := AsconVrf.card_block
  rw [Ideal.Mode.rare, N, cx]
  have := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (n.choose 2))
  simp only [Nat.cast_pow, Nat.cast_ofNat] at this ⊢
  generalize (Nat.card M.out.range : ℝ) = z at this ⊢
  change _ + W ^ _ * _ + W ^ 2 / _ ≤ _
  ring_nf at this ⊢; linarith
variable {ν : (z : Z) → PMF (V z)}
theorem short_lands {B₀} {B : Calling ((short In).frame V).keyed.tested} {q d h n}
    (e : ∀ pk, B.real pk = B₀ pk) (h₁ : ∀ pk, Law.Calls (onOracle asks) (B pk) n)
    (h₂ : ∀ pk, Counted (Sum.elim ((short In).frame V).keyed.tested.mark all) (Sum.elim tests fun _ => true) 1 q d h (B pk))
    (h₃ : ∀ pk, Counted (Sum.elim ((short In).frame V).keyed.tested.mark all) (Sum.elim (hashes all) fun _ => false) 1 q d
      (1 + (1 + 1) * n + h) (B pk)) : ShortLands ν B₀ B q d h n := by
  let f : (c : ((Hash In ⊕ Z) ⊕ ((short In).frame V).keyed.tested.Ask) ⊕ Bool × Block) → Prog _ (Two (shortBeside In V).Ans
      (shortBeside In V).keyed.tested.Reply) (Two (Two (Two (fun _ => Block) V) ((short In).frame V).keyed.tested.Reply) (fun _ => Block) c) := fun
    | .inl (.inl c) => left (left (call c)) | .inr a => left (right (call a)) | .inl (.inr m) => right (call m)
  have lift {o o' m} (e₁ : ∀ c, o' (.inl (.inl c)) = o (.inl (.inl c))) (e₂ : ∀ c, o' (.inl (.inr c)) = o (.inr c))
      (e₃ : ∀ c, o' (.inr c) = o (.inl (.inr c))) (pk) (c : Counted (Sum.elim ((short In).frame V).keyed.tested.mark all) o 1 q d m (B pk)) :
      Counted (shortBeside In V).keyed.tested.mark o' 1 q d m (inMode B pk) := by
    have := (Ideal.counted_serve (β := Unit) (host := fun _ x (u : Unit) => (·, u) <$> f x) c (a' := (shortBeside In V).keyed.tested.mark) (o' := o') ?_ ?_
      (pre := pure ()) (n := 0) trivial fun _ => ()).map (·.1.1)
    · simp only [pure_bind, serve_still, Functor.map_map, id_map', zero_add] at this; exact this
    · rintro _ ((x | x | x | x) | x) s hx
      exacts [⟨_, by exact ⟨rfl, (congrArg _ (e₁ x)).le, fun _ => trivial⟩, rfl⟩, (nomatch hx), (nomatch hx),
        ⟨_, by exact ⟨rfl, (congrArg _ (e₃ (.peek x))).le, fun _ => trivial⟩, rfl⟩, ⟨_, by exact ⟨rfl, (congrArg _ (e₂ x)).le, fun _ => trivial⟩, rfl⟩]
    · rintro _ ((x | x) | x) s
      exacts [⟨(congrArg _ (e₁ x)).le, fun _ => trivial⟩, ⟨(congrArg _ (e₃ x)).le, fun _ => trivial⟩, ⟨(congrArg _ (e₂ x)).le, fun _ => trivial⟩]
  have bud : Ideal.Mode.Budget (inMode B) q d h q d (h + 2 * n + 1) n :=
    ⟨fun pk => lift (by rintro (_ | _) <;> rfl) (fun _ => rfl) (by rintro (_ | _ | _) <;> rfl) pk (h₂ pk),
    fun pk => lift (by rintro (_ | _) <;> rfl) (fun _ => rfl) (by rintro (_ | _ | _) <;> rfl) pk
      ((h₃ pk).mono le_rfl le_rfl le_rfl (by omega)),
    fun pk => Nizk.calls_via_one (by rintro ((_ | _ | _ | _) | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) (h₁ pk)⟩
  have t := short_telling (.random ν) (Proof.whole_random ν) _ bud
  refine ⟨.symm ((short_atAscon ..).trans ?_), bud, t, fun W hn w w' hW => ?_⟩
  · have same (pk) : (computedShort (inMode B pk)).Same (B₀ pk) := by
      refine Eq.mp (congrArg (Prog.Same _) (e pk)) (Eq.mpr (congrArg (Prog.Same · _) (via_via ..)) (Prog.Same.via_host _ fun c => ?_))
      rcases c with (c | m) | a
      · simp only [left, via_call]; exact .refl _
      · simp only [Core.right, via_call]; exact .refl _
      · simp only [left, Core.right, via_call]; exact (Prog.Same.sample_pure _ pure).symm
    exact congrArg₂ (|· - ·|) (Prog.Same.pr (.right _ fun y => .left (.serve (same _) _ _) _) _)
      (Prog.Same.pr ((Prog.Same.serve (.right _ fun y => .left (.serve (same _) _ _) _) _ _).map _) _)
  refine (t.trans (add_le_add (min_le_right _ _) le_rfl)).trans ?_
  have c := AsconVrf.choose_le hn
  have hn' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have x0 : 0 ≤ work q (max d (n + 1)) h := sq_nonneg _
  have y0 : 0 ≤ work q d (h + 2 * n + 3 : ℕ) := sq_nonneg _
  simp only [Ideal.rounds, show h + 2 * n + 1 + 2 = h + 2 * n + 3 from rfl]
  generalize work q (max d (n + 1)) h = x at *
  generalize work q d (h + 2 * n + 3 : ℕ) = y at *
  have s1 : √(8 * x * (2 / 2 ^ 128)) ≤ √(16 * W / 2 ^ 128) := Real.sqrt_le_sqrt (by linarith)
  have s2 : √(x * (1 / 2 ^ 128 - 2 * (2 / 2 ^ 128))) = 0 := Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos x0 (by norm_num))
  have a3 : y ^ 3 / 2 ^ 384 ≤ (W / 2 ^ 128) ^ 3 := by rw [div_pow, ← pow_mul]; gcongr
  have a2 : y ^ 2 ≤ (2 ^ 128) ^ 2 := by gcongr; linarith
  rw [s2]
  linarith
section
variable {G : Type} {RG : G → Type} [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] [∀ z, Finite (V z)] [∀ z, Nonempty (V z)]
/-- AsconVrf.held and AsconVrf.passed_counts, for any oracles of the frame. -/
theorem passedOn_counts {D : Told RG V} (ok : D.Ok) {E : Env G RG} (hE : Quantum.Tabled E all) {Y} (μ : PMF Y) {A : Calling (D.outputs Y)} {q d h n}
    (u : A.Meets q d h n) : let B' := passedOn D μ A
    (∀ pk, Law.Calls (onOracle asks) (B' pk) n) ∧ (∀ pk, Counted (Sum.elim D.F.keyed.tested.mark all) (Sum.elim tests fun _ => true) 1 q d h (B' pk)) ∧
    ∀ o r w, (∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r) → (∀ pk c x y, Law.Calls o (D.F.claim pk c x y) w) →
      (∀ s k, Law.Calls o (D.F.witness s k) 0) →
      ∀ pk, Counted (Sum.elim D.F.keyed.tested.mark all) (Sum.elim (hashes o) fun _ => false) 1 q d (r + (1 + w) * n + h) (B' pk) := by
  let B : Calling D.values := (passingLayer _ (Normal.toValues id Normal.named μ)).run A
  have : ∀ c, Nonempty (Two (Normal.Hash (Two RG V) ((D.F.PK × D.F.In) × D.F.Val) Y) (D.outputs Y).Reply c) := by
    rintro (((c | c) | c) | e | (_ | _) | p)
    exacts [inferInstance, inferInstance, ⟨μ.support_nonempty.some⟩, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
  have s : Sends (Sum.elim Sum.isLeft all) B n := sends_iff.2 fun k => calls_of_drawn full ((drawn_layer ..).symm ▸
    (holder_counts D.Γ D.gen D.key D.prove μ _ n fun k => calls_drawn _ (sends_iff.1 u.2 k)).1 k)
  have ct (o b) (ho : ∀ c, o (.inr c) = false) (k) : Counted (Sum.elim Sum.isLeft all) (Sum.elim o fun _ => b) 1 q d h (B k) := by
    have := counted_layer (holder_lift D.Γ D.gen D.key D.prove μ ho) (by rintro ((c | c) | c) u; exacts [inferInstance, inferInstance, nomatch u]) b
      (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (u.1 k)) u.2 k
    simpa only [zero_mul, zero_add] using this
  have : ∀ c, Nonempty (Two (Two (Two RG V) D.values.Reply) (fun _ : Bool × AsconVrf.Block => AsconVrf.Block) c) :=
    fun | .inl _ => inferInstance | .inr _ => inferInstance
  refine ⟨fun pk => calls_of_drawn full ((drawn_passing ..).symm ▸ (tellerLifts _ _ _ _ D _ (fun z => .pure (Classical.arbitrary _)) ok hE _
    1 q d h n fun k => calls_drawn _ (sends_iff.1 s k)).1 pk), fun pk => by
    show Counted _ _ 1 q d h ((passing _ D.teller).run B pk); simpa using ((teller_tests D).pass true).counted (ct onZ true fun _ => rfl) s pk,
    fun o r w hr hw h0 pk => ((teller_hashes D hr hw h0).pass false).counted (ct (onG o) false fun _ => rfl) s pk⟩
end
theorem shortGame : ShortGame := by
  intro In Γ C e c z co sa H dg n₀ y₀ hx D Y μ A q d h n u
  let R := short In; let L := R.form Γ C e c z co sa
  have f := hashedForms _ _ _ _ _ _ _ _ _ _ (leanFaker Γ z H dg n₀ sa co) (L.tells H _) (R.frame _)
    (Vole.Outer.fixed (S := L.S) C.rel ((), fun _ _ => ())).hiding ((), fun _ _ => ()) id (R.offset · ≠ 0) y₀
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨calls_left_right _, fun _ => calls_left_right _⟩,
      ((R.framed _ Γ _ _ 4 C hx (short_opens In) _).2.2 _ _ _ _).2, fun _ w h => ⟨h.1, h.2 (w, _) ((PMF.mem_support_pure_iff ..).2 rfl)⟩⟩
  have : ∀ x, Finite (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => Finite.of_fintype (Pt.Ans (S := L.S) x)
  have : ∀ x, Nonempty (Pt.Ans (R := C.rel) (X := L.X) x) := fun x => ⟨(Pt.law (S := L.S) x).support_nonempty.some⟩
  have k := passedOn_counts (D := D) f.1 (Quantum.Lifting.tabled_random (fun _ : Hash In => unif Block) _) μ u
  refine ⟨⟨fun k => counted_drawn _ (u.1 k), fun k => calls_drawn _ (sends_iff.1 u.2 k)⟩, short_lands (fun pk => ?_) k.1 k.2.1
    (k.2.2 all 1 1 (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial)⟩
  simp only [Calling.real, passedOn, drawn_passing, drawn_layer]; rfl
end Vrf.Symmetric.Rows
