import ShallowCiphers.Background.Basic
import ShallowCiphers.Oracle.Machines
import Shared.Cryptography.ExtraGates.Indist
import Shared.Cryptography.Monotonic
import Shared.Cryptography.Spaces

/-! # A scheme of machines gives the weak form of encryption

The machines become circuits, all strings are padded to one length, and the coins of the key generation serve as the secret
key. -/

noncomputable section
namespace ShallowCiphers.Oracle
open Complexity Cryptography Filter

variable {O : Oracle}

section
variable {e : ℕ → Tree} {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Y t)]

private theorem oTime_of_efficient {f : ∀ t, X t → Y t} (h : O.Efficient f) (ht : PTime e fun t => t) :
    OTime (ext e X) (fun p => f p.1 p.2) fun _ => O.answer :=
  OTime.pull (e := enc) (f := fun p : Σ t, X t => f p.1 p.2) (PolyTimeWith.oTime h) id (PTree.node ht.weaken PTime.var)

/-- Over inputs of polynomial length, the number of coins need not depend on the input. -/
private theorem exists_common_coins {f : ∀ t, X t → Law (Y t)} (h : O.PPT f) (ht : PTime e fun t => t) (short : Bounded e X) :
    ∃ (r : ℕ → ℕ) (g : ∀ t, X t × Str (r t) → Y t), PTime e r ∧
      OTime (ext e fun t => X t × Str (r t)) (fun p => g p.1 p.2) (fun _ => O.answer) ∧
      ∀ t x, f t x = law fun ρ => g t (x, ρ) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := (hr.ptime.pull (e' := ext e X) id (PTree.node ht.weaken PTime.var)).pbound.exists_forall_le short
  obtain ⟨N, hN, le'⟩ := hb.exists_ptime
  have fits (t) (x : X t) : r ⟨t, x⟩ ≤ N t := (le _).trans (le' _)
  have input : PTree (ext e fun t => X t × Str (N t)) fun p => enc (⟨p.1, p.2.1⟩ : Σ t, X t) :=
    PTree.node ht.weaken PTime.var.fst
  have count := hr.ptime.pull _ input
  have cut : PTime (ext e fun t => X t × Str (N t)) fun p i => p.2.2 (Fin.castLE (fits p.1 p.2.1) i) := by ptime
  exact ⟨N, fun t p => g ⟨t, p.1⟩ fun i => p.2 (Fin.castLE (fits t p.1) i), hN,
    OTime.pull (e := enc) (f := fun q : Σ p : Σ t, X t, Str (r p) => g q.1 q.2) (PolyTimeWith.oTime hg)
      (fun p : Σ t, X t × Str (N t) => ⟨⟨p.1, p.2.1⟩, fun i => p.2.2 (Fin.castLE (fits _ _) i)⟩) (input.node cut),
    fun t x => (eq ⟨t, x⟩).trans (law_comp (law_restrict (Fin.castLE_injective (fits t x))) _).symm⟩

/-- A string that a machine writes has polynomial length. -/
private theorem short_of_oTime {k : ℕ → ℕ} {x : ∀ t, Str (k t)} (h : OTime e x fun _ => O.answer) : PSize e k :=
  (h.apply (γ := fun _ => ℕ) (fun t _ => k t) (.of_listed_fin PTime.var.listed)).size

end

/-- `HasRandomCirc`, relative to O. -/
private def HasRandomCirc (O : Oracle) {X Y : Type} [Bits X] [Bits Y] (f : X → Law Y) (T : ℕ) : Prop :=
  ∃ r ≤ T, ∃ g : X × Str r → Y, O.HasCirc g T ∧ ∀ x, f x = law fun ρ => g (x, ρ)

/-- `Encryption.HasSize`, relative to O. -/
private structure HasSize (O : Oracle) {p s c : ℕ} (E : Encryption (Str p) (Str s) F2 (Str c)) (T : ℕ) : Prop where
  gen : O.HasRandomCirc (fun _ : Unit => E.gen) T
  enc : O.HasRandomCirc (Function.uncurry E.enc) T
  dec : O.HasCirc (Function.uncurry E.dec) T
  short : p ≤ T ∧ c ≤ T

private theorem exists_hasSize {p s c : ℕ → ℕ} {E : ∀ t, Encryption (Str (p t)) (Str (s t)) F2 (Str (c t))}
    (gen : O.Samplable fun t => (E t).gen) (encrypt : O.PPT fun t => Function.uncurry (E t).enc)
    (decrypt : O.Efficient fun t => Function.uncurry (E t).dec) :
    ∃ T, Shared.PolyBounded T ∧ ∀ t, O.HasSize (E t) (T t) := by
  obtain ⟨r, keys, hr, hkeys, generates⟩ := gen
  replace hr := hr.ptime
  -- The lengths of keys and ciphertexts are polynomial, so they can be given as advice.
  have someKeys := (oTime_of_efficient hkeys PTime.self).pull (e' := enc) (fun t => ⟨t, fun _ => 0⟩)
    (PTime.ptree_ext (by ptime))
  have keyLengths : PSize enc fun t => (t, p t, s t) := PTime.self.size.pair
    ((short_of_oTime (someKeys.apply fun _ k => k.1)).pair (short_of_oTime (someKeys.apply fun _ k => k.2)))
  have lengths : PSize enc fun t => ((t, p t, s t), c t) := by
    let e (t : ℕ) : Tree := enc (t, p t, s t)
    have hp : PTime e p := PTree.self.snd.fst
    obtain ⟨r', g, hr', hg, -⟩ := exists_common_coins (e := e) encrypt PTree.self.fst (by ptime)
    have one := hg.pull (e' := e) (fun t => ⟨t, (fun _ => 0, 0), fun _ => 0⟩) (PTime.ptree_ext (by ptime))
    exact keyLengths.pair ((short_of_oTime one).pull_of_size id keyLengths)
  let e (t : ℕ) : Tree := enc ((t, p t, s t), c t)
  have ht : PTime e fun t => t := PTree.self.fst.fst
  have hp : PTime e p := PTree.self.fst.snd.fst
  have hs : PTime e s := PTree.self.fst.snd.snd
  have hc : PTime e c := PTree.self.snd
  replace hr : PTime e r := hr.pull id ht
  obtain ⟨r', g, hr', hg, encrypts⟩ := exists_common_coins encrypt ht (by ptime)
  obtain ⟨G, hG, genSize⟩ := hasCirc_of_oTime (y₀ := fun _ => (fun _ => 0, fun _ => 0)) (oTime_of_efficient hkeys ht)
    (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
  obtain ⟨C, hC, encSize⟩ := hasCirc_of_oTime (f := g) (y₀ := fun _ _ => 0) hg
    (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
  obtain ⟨D, hD, decSize⟩ := hasCirc_of_oTime (y₀ := fun _ => none) (oTime_of_efficient decrypt ht)
    (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
  have total := (((hG.add hC).add hD).add (hr.pbound.add hr'.pbound)).add (hp.pbound.add hc.pbound)
  exact ⟨_, polyBounded_of_pbound (total.pull_of_size id lengths), fun t =>
    ⟨⟨r t, by simp; omega, fun z => keys t z.2, ((genSize t).comp_proj IsProj.id.snd).mono (by simp; omega), fun _ => generates t⟩,
      ⟨r' t, by simp; omega, g t, (encSize t).mono (by simp; omega), encrypts t⟩, (decSize t).mono (by simp; omega),
      by simp; omega⟩⟩

/-- Unused coins do not matter. -/
private theorem exists_padded_coins {X Y : Type} [Bits X] [Bits Y] {f : X → Law Y} {T m : ℕ} (h : O.HasRandomCirc f T)
    (le : T ≤ m) : ∃ g : X × Str m → Y, O.HasCirc g T ∧ ∀ x, f x = law fun coins => g (x, coins) := by
  obtain ⟨r, few, g, size, draws⟩ := h
  exact ⟨fun z => g (z.1, fun i => z.2 (i.castLE (few.trans le))), size.comp_proj (by fun_prop), fun x =>
    (draws x).trans (law_comp (law_restrict (Fin.castLE_injective _)) _).symm⟩

/-- Pad all strings to m bits, and let the coins of the key generation be the secret key. -/
private theorem padded_scheme {p s c T m S : ℕ} {E : Encryption (Str p) (Str s) F2 (Str c)} (small : O.HasSize E T)
    (room : T + T ≤ m) (correct : E.Correct (1 / 10))
    (secure : (E.view fun _ => 1) ≈[O.gates; S, 1 / 10] E.view fun _ => 0) :
    ∃ (publicKey : Str m → Str m) (enc : Str m × F2 × Str m → Str m) (dec : Str m × Str m → F2),
      O.HasCirc publicKey m ∧ O.HasCirc enc m ∧ O.HasCirc dec m ∧
      (9 / 10 : ℝ) ≤ (unif (Str m × F2 × Str m)).pr (fun (k, b, r) => dec (k, enc (publicKey k, b, r)) = b) ∧
      ∀ A : Str m × Str m → F2, O.HasCirc A S →
        (unif (Str m × F2 × Str m)).pr (fun (k, b, r) => A (publicKey k, enc (publicKey k, b, r)) = b) ≤ 4 / 5 := by
  have le : T ≤ m := by omega
  obtain ⟨gen, genSize, generates⟩ := exists_padded_coins small.gen le
  obtain ⟨enc, encSize, encrypts⟩ := exists_padded_coins small.enc le
  have keys : O.HasCirc (fun k => gen ((), k)) T := genSize.comp_proj (by fun_prop)
  have experiment (Q : F2 → Str p × Str s → Str c → Prop) :
      (unif (Str m × F2 × Str m)).pr (fun z => Q z.2.1 (gen ((), z.1)) (enc (((gen ((), z.1)).1, z.2.1), z.2.2))) =
        (unif F2).ex fun b => E.gen.ex fun k => (E.enc k.1 b).pr (Q b k) := by
    simp only [pr_unif_prod, generates (), fun k b => show E.enc k b = _ from encrypts (k, b), ex_law, pr_law]
    exact Law.ex_comm ..
  have message : IsProj fun o : Option F2 => o.elim 0 id := IsProj.id.bit (β := Option F2) (Sum.inr ())
  refine ⟨fun k => resize p m (gen ((), k)).1, fun z => resize c m (enc ((resize m p z.1, z.2.1), z.2.2)),
    fun z => (E.dec (gen ((), z.1)).2 (resize m c z.2)).elim 0 id,
    (keys.mono le).proj_comp (isProj_resize.comp IsProj.id.fst),
    ((encSize.mono le).comp_proj (by fun_prop)).proj_comp isProj_resize,
    ((small.dec.comp (((keys.comp_proj IsProj.id.fst).proj_comp IsProj.id.snd).prodMk
      ((isProj_resize.comp IsProj.id.snd).with (s := 0)))).mono room).proj_comp message, ?_⟩
  simp only [resize_resize (small.short.1.trans le), resize_resize (small.short.2.trans le)]
  refine ⟨?_, fun A size => ?_⟩
  · rw [experiment fun b k y => (E.dec k.2 y).elim 0 id = b]
    refine Law.const_le_ex _ fun b => le_trans ?_ (E.gen.ex_mono (φ := fun k => 1 - E.error k b) fun k => ?_)
    · rw [Law.ex_sub, Law.ex_const]
      linarith [correct b]
    · exact (Law.pr_not ..).ge.trans (Law.pr_mono _ fun y right => by rw [not_not.1 right]; rfl)
  · have close := (abs_le.1 (secure (fun z => A (resize p m z.1, resize c m z.2)) (size.comp_proj (by fun_prop)))).2
    rw [experiment fun b k y => A (resize p m k.1, resize c m y) = b, ex_unif_F2]
    simp only [Encryption.view, Law.pr_bind, Law.pr_map] at close
    simp only [← F2.ne_one_iff, Law.pr_not, Law.ex_sub, Law.ex_const]
    linarith

/-- A scheme of machines gives the weak form, even if it is secure only infinitely often. -/
theorem SchemeExists.encryptionExists (h : O.SchemeExists InfinitelyOften) : O.EncryptionExists := fun j => by
  obtain ⟨p, s, c, E, gen, encrypt, decrypt, secure⟩ := h
  obtain ⟨T, ⟨d, polynomial⟩, small⟩ := exists_hasSize gen encrypt decrypt
  have large : ∀ᶠ t : ℕ in atTop, 2 * (t ^ d + d) ≤ t ^ (d + 1) ∧ 10 ≤ t := by growth
  refine (tendsto_pow_atTop (α := ℕ) d.succ_ne_zero).frequently (((secure ((d + 1) * j + 1)).and_eventually large).mono ?_)
  rintro t ⟨⟨correct, hides⟩, room, ten⟩
  have tenth : 1 / ((t ^ ((d + 1) * j + 1) : ℕ) : ℝ) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ten.trans (Nat.le_self_pow (by omega) t))
  simp only [← pow_mul]
  exact padded_scheme (small t) (le_trans (by linarith [polynomial t]) room) (fun b => (correct b).trans tenth)
    ((hides 1 0).mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) tenth)

/-- So does PKE(β) for β > 1. -/
theorem PKE.encryptionExists {β : ℝ} (h : O.PKE β) (one_lt : 1 < β) : O.EncryptionExists := by
  obtain ⟨p, s, c, E, gen, encrypt, decrypt, secure⟩ := h
  refine SchemeExists.encryptionExists ⟨p, s, c, E, gen, encrypt, decrypt, Polynomially.infinitelyOften fun j =>
    secure.of_le (fun _ _ _ _ _ h size advantage => ⟨h.1.mono advantage, fun b b' => (h.2 b b').mono size advantage⟩) ?_⟩
  have log := Real.tendsto_logb_atTop one_lt_two |>.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, log.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (sub_pos.2 one_lt)).comp log).eventually_ge_atTop (j : ℝ)] with t pos log_pos large
  refine ⟨by positivity, Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))⟩
  simp only [Function.comp_apply] at log_pos large
  rw [Real.rpow_sub_one log_pos.ne', le_div_iff₀ log_pos] at large
  rwa [← Real.logb_le_iff_le_rpow one_lt_two (by positivity), Nat.cast_pow, Real.logb_pow]

end ShallowCiphers.Oracle
