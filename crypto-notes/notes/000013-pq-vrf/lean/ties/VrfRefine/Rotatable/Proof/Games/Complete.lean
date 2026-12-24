import VrfRefine.Rotatable.Proof.Games.Honest
import VrfRefine.Rotatable.Proof.Games.Unique
import VrfRefine.Rotatable.Proof.Proves
import Vrf.Hash.Proof.Honest
/-! # Honest proofs of the crate are accepted -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Vrf.Core (Scheme)
variable {cap : ℕ} {g : Table cap} {long : Bool}

theorem read_write {pk p} (h : IsPub g long pk p) : val g (readPub (writePub p)) = some p := by
  have l (n a) : (le n a).length = n := by simp [le]
  have s : pk.seed.val < 2 ^ 128 := pk.seed.bv.isLt
  rw [readPub, writePub, pair_eq h, if_pos (by simp [l]), val_map, List.take_left' (l _ _), List.drop_left' (l _ _), el_le, number_le,
    Nat.mod_eq_of_lt s, ← h.model]
theorem lab_injective : Function.Injective lab := fun a b e => by
  have lt (y : keys.Label) : number (bytes y.val) < 2 ^ 320 := (number_lt _).trans_eq (congrArg (2 ^ ·) (by rw [Rust.bytes_length, y.property]; rfl))
  have := congrArg num320 e
  rw [lab, lab, num320_el, num320_el, Nat.mod_eq_of_lt (lt a), Nat.mod_eq_of_lt (lt b)] at this
  exact Aeneas.Std.Array.ext _ _ (Rust.bytes_injective (number_inj (by simp) this))
theorem written_some {α : Type} {w : α → Result (alloc.vec.Vec U8)} {r b} (e : written w r = ok (some b)) :
    ∃ π v, opt r = some π ∧ w π = ok v ∧ bytes v.val = b := by
  rcases r with π | _
  · simp only [written, opt, Option.elim_some, map_eq_pure_bind] at e
    obtain ⟨v, hv, e⟩ := of_bind_ok e
    exact ⟨π, v, rfl, hv, Option.some.inj (Result.ok_injective e)⟩
  · cases Result.ok_injective e
theorem spec_of {α : Type} {c : Result α} {a} {P : α → Prop} (e : c = ok a) (h : P a) : c ⦃ P ⦄ := e ▸ (spec_ok _).2 h
variable [X : Ext]
theorem passes_of {α : Type} {w : α → Result (alloc.vec.Vec U8)} {r m t y} (h : Builds long) (V : Verifies g long) (A : Audits g long)
    (e : written w r = ok m) (c : m.elim (Stalls g) fun b => ∀ π : Octets, bytes π.val = b → val g (judge h t π) = some y) :
    Passes g long t y m := by
  rcases m with _ | b
  · exact c
  obtain ⟨-, v, -, -, ev⟩ := written_some e
  exact ⟨v.slice, ev, by rw [verdict_eq h V A, c _ ev]⟩
omit X in
theorem elim_mono {α : Type} {m : Option α} {a : Prop} {f f' : α → Prop} (h : m.elim a f) (i : ∀ x, f x → f' x) : m.elim a f' := by
  cases m; exacts [h, i _ h]
theorem complete_of (ke : KeysExact) (h : Builds long) (V : Verifies g long) (A : Audits g long) (E : Evaluates g long)
    (P : Proves g long) (Ro : Rotates g long) : Complete g long where
  key G I s s' b sk k pk hk hp hb d := by
    obtain ⟨⟨m, t⟩, e, rfl, -⟩ := spec_imp_exists (P.key G I s s' b sk k hk hb d)
    obtain ⟨⟨r, t'⟩, e₁, e⟩ := of_bind_ok e
    obtain ⟨m', e₂, e⟩ := of_bind_ok e
    cases Result.ok_injective e
    rw [e₁, bind_tc_ok]
    refine spec_of e₂ (passes_of h V A e₂ (elim_mono (key_complete ke hk.opens _) fun b v π eπ => ?_))
    exact val_onPub.2 ⟨_, hp ▸ read_write hk.pub, by rw [val_map, eπ, v]; rfl⟩
  labels G I s s' b sk k pk xs hk hp hb d n := by
    obtain ⟨⟨m, t⟩, e, rfl, -⟩ := spec_imp_exists (P.labels _ G asIs (bytes ·.val) xs I s s' b sk k (fun _ => (spec_ok _).2 rfl) hk hb d)
    obtain ⟨⟨r, t'⟩, e₁, e⟩ := of_bind_ok e
    obtain ⟨m', e₂, e⟩ := of_bind_ok e
    cases Result.ok_injective e
    rw [e₁, bind_tc_ok]
    refine spec_of e₂ (passes_of h V A e₂ (elim_mono (labels_complete ke n hk.opens _ _) fun b v π eπ => ?_))
    refine val_onPub.2 ⟨_, hp ▸ read_write hk.pub, ?_⟩
    rw [val_map, eπ, v]
    exact congrArg some (List.ext_getElem (by simp) fun _ _ _ => by simp)
  rotation G I s s' b old new k k' pk pk' r₀ r y y' e hk hk' hp hp' e₀ keep rel he hy hb d := by
    have ne : k.2.odd ≠ k'.2.odd := fun u => by
      have := E.relabel old new k k' (Array.repeat 40#usize 0#u8) hk hk'
      rw [checked, e₀, bind_tc_ok, if_pos u] at this
      obtain ⟨o, eo, ho⟩ := spec_imp_exists this
      simp only [opt, Option.elim_some, map_eq_pure_bind] at eo
      obtain ⟨_, a, eo⟩ := of_bind_ok eo
      obtain ⟨_, -, a⟩ := of_bind_ok a
      cases Result.ok_injective a; cases Result.ok_injective eo; cases ho
    obtain ⟨⟨m, r', t⟩, e, rfl, -⟩ := spec_imp_exists (Ro h G I s s' b old new k k' r₀ r y y' hk hk' e₀ keep rel
      (by rw [hb, hy, Nat.log2_two_pow]) d)
    obtain ⟨⟨π, r'', t'⟩, e₁, e⟩ := of_bind_ok e
    obtain ⟨m', e₂, e⟩ := of_bind_ok e
    cases Result.ok_injective e
    rw [e₁, bind_tc_ok]
    refine spec_of e₂ (passes_of h V A e₂ ?_)
    rw [rel]
    refine elim_mono (rotation_complete ke h hk.opens hk'.opens ne he (by rw [List.length_map, hy]) _) fun b v π eπ => ?_
    exact val_onPub.2 ⟨_, hp ▸ read_write hk.pub, val_onPub.2 ⟨_, hp' ▸ read_write hk'.pub, by rw [val_map, eπ, rel, v]; rfl⟩⟩

omit X in
theorem draws_tape (s : List U8) {n} (h : n ≤ s.length) : Draws tape s (bytes (s.take n)) (s.drop n) := fun buf e => by
  obtain rfl : buf.val.length = n := by simpa [h] using e
  simp only [tape, if_pos h]; exact (spec_ok _).2 ⟨rfl, rfl, by simp⟩
/-- A key pair that the crate generates. -/
def Made (g : Table cap) (long : Bool) (κ : Octets × Option keys.SecretKey) : Prop :=
  ∃ sk k, κ.2 = some sk ∧ IsSecret g long sk k ∧ bytes κ.1.val = writePub k.2
theorem keygen_made (V : Verifies g long) (E : Evaluates g long) (odd) :
    ∀ κ ∈ (fixed g (vrf (cap := cap) long odd).keygen).support, Made g long κ := fun κ m => by
  simp only [fixed_bind, PMF.mem_support_bind_iff, Vrf.Hash.fixed_pure, PMF.mem_support_pure_iff] at m
  obtain ⟨b, -, rfl⟩ := m
  generalize hs : unbytes (.ofFn b) = s
  have l : s.length = keyBits long / 8 + 16 := by simp [← hs]
  obtain ⟨⟨r, t⟩, e, -, m⟩ := spec_imp_exists (E.keygen _ tape s _ _ odd _ _ (by simp [l]) (by simp [l]) (draws_tape s (n := keyBits long / 8) (by omega))
    (draws_tape _ (n := 16) (by simp [l])))
  rcases r with sk | _
  swap; · cases m
  obtain ⟨k, -, hk⟩ := m
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (V.writePub _ _ hk.pub)
  simp only [e, bind_tc_ok, uncurry_apply_pair, opt, Option.elim_some, keys.SecretKey.public_key, eu, got_ok, Option.getD_some]
  exact ⟨sk, k, rfl, hk, by simpa using hu⟩
theorem fails_not (E : Evaluates g long) (C : Complete g long) (odd) {κ} (hκ : Made g long κ) (x a) (b : Bool) (st : b → ¬ Stalls g) :
    fixed g ((vrf (cap := cap) long odd).fails b κ.1 (κ.2, κ.2) x a) = .pure False := by
  obtain ⟨pk, _⟩ := κ
  obtain ⟨sk, k, rfl, hk, hp⟩ := hκ
  obtain ⟨⟨l, r, s⟩, n, hs⟩ := a
  have fit : (l ++ x :: r).length ≤ Usize.max := by have := Usize.bounds_eq; simp at n ⊢; rcases this with e | e <;> rw [e] <;> scalar_tac
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (E.label _ asIs (bytes ·.val) x sk k (fun _ => (spec_ok _).2 rfl) hk)
  obtain ⟨m, e, pm⟩ := spec_imp_exists (C.labels _ tape s _ _ sk k pk (.from _ fit) hk hp (by simp [show s.length = 224 from hs])
    (draws_tape s (n := 224) (by exact hs.ge)) (by simp at n ⊢; omega))
  obtain ⟨⟨o, t⟩, e₁, e₂⟩ := of_bind_ok e
  simp only [Scheme.fails, pure_bind, Option.bind_some, dif_pos fit, e₁, ey, bind_tc_ok, uncurry_apply_pair, map_ok, got_ok]
  rcases m with _ | c
  · rcases o with π | _
    · simp only [uncurry_apply_pair, written, opt, Option.elim_some, map_eq_pure_bind] at e₂
      obtain ⟨_, -, e₂⟩ := of_bind_ok e₂
      cases Result.ok_injective e₂
    · simp only [opt, Option.elim_none, got_ok]
      cases b; exacts [by simp, (st rfl pm).elim]
  obtain ⟨π, v, eo, ev, ec⟩ := written_some e₂
  obtain ⟨π', eπ, vd⟩ := pm
  obtain rfl : π' = v.deref := Slice.ext _ _ (Rust.bytes_injective (by simpa [eπ] using ec.symm))
  simp only [eo, Option.elim_some, ev, bind_tc_ok, got_ok, dif_pos fit, vd, map_pure]
  simp [hy]
theorem correct_of (V : Verifies g long) (E : Evaluates g long) (C : Complete g long) : Correct g long := fun odd => by
  have K := keygen_made V E odd
  have zero {α : Type} (U) (win : ((vrf (cap := cap) long odd).system U).Goal α) (A) (hw : ∀ a s, (∀ i, ∃ κ, Made g long κ ∧ s.1 i = κ.1 ∧
      s.2.1 i = (κ.2, κ.2)) → fixed g (win a s) True = 0) : ((vrf long odd).system U).chance (.fixed g) win A = 0 := by
    simp only [Vrf.Core.System.chance, Env.Pr, Env.law_fixed, Quantum.Code.run, Vrf.Core.System.game, fixed_bind]
    rw [Vrf.Hash.bind_true_zero fun y hy => Vrf.Hash.bind_true_zero fun r hr => hw _ _ (Vrf.Hash.fixed_serve_inv
      (Inv := fun s : ((vrf (cap := cap) long odd).system U).State => ∀ i, ∃ κ, Made g long κ ∧ s.1 i = κ.1 ∧ s.2.1 i = (κ.2, κ.2))
      (fun x s hs r hr => ?_) _ _ ?_ r hr)]
    · rfl
    · rcases x with x | x | (⟨i, x, a⟩ | i) | x <;>
        simp only [Vrf.Core.System.host, fixed_map, Vrf.Hash.fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
      · obtain ⟨_, -, rfl⟩ := hr; exact hs
      · obtain ⟨_, -, rfl⟩ := hr; exact hs
      · obtain ⟨_, ⟨w, rfl, rfl⟩, rfl⟩ := hr
        intro j
        by_cases hj : j = i
        · subst hj; obtain ⟨κ, hκ, e₁, e₂⟩ := hs j; exact ⟨κ, hκ, e₁, by simp [e₂]⟩
        · simpa [Function.update_of_ne hj] using hs j
      · obtain ⟨_, rfl, rfl⟩ := hr; exact hs
      · exact x.elim
    · simp only [fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hy
      exact fun i => ⟨v i, K _ (Vrf.Hash.mem_fixed_each hv i), rfl, rfl⟩
  refine ⟨fun U A => zero U _ A fun a s hs => ?_, fun st => ⟨fun x a => ?_, fun U due A => zero U _ A fun a s hs => ?_⟩⟩
  · obtain ⟨κ, hκ, e₁, e₂⟩ := hs a.1
    rw [Scheme.errs, e₁, e₂, fails_not E C odd hκ _ _ _ (by simp)]; simp [PMF.pure_apply]
  · rw [Scheme.gapAt, Env.Pr, Env.law_fixed, fixed_bind, Vrf.Hash.bind_true_zero fun κ m => ?_]; · rfl
    rw [fails_not E C odd (K κ m) _ _ _ fun _ => st]; simp [PMF.pure_apply]
  · obtain ⟨κ, hκ, e₁, e₂⟩ := hs a.1
    rw [Scheme.gaps, fixed_map, e₁, e₂, fails_not E C odd hκ _ _ _ fun _ => st, PMF.pure_map]; simp [PMF.pure_apply]
end VrfRefine.Rotatable.Play
