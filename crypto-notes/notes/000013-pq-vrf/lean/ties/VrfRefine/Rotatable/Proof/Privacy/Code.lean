import VrfRefine.Rotatable.Proof.Privacy.Counts
/-! # The back on bytes as a program of the model -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Vrf.Math (F320)
open Rust (bytes unbytes)
open Vrf.Nizk
variable {cap N D : ℕ} {α : Type} {long : Bool} {g : Table cap}

theorem fixed_abs {Q Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (g' : (z : Z') → V' z) (abs : σ → τ)
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {Inv : σ → Prop}
    (e : ∀ x s, Inv s → (∀ r ∈ (fixed g (h x s)).support, Inv r.2) ∧ (fixed g (h x s)).map (fun r => (r.1, abs r.2)) = fixed g' (h' x (abs s)))
    (p : Prog Q R α) {s : σ} (hs : Inv s) : (fixed g (p.serve h s)).map (fun r => (r.1, abs r.2)) = fixed g' (p.serve h' (abs s)) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg q.bind (funext fun b => ih b hs))
  | ask x k ih =>
    show (fixed g (h x s >>= _)).map _ = fixed g' (h' x (abs s) >>= _)
    rw [fixed_bind, fixed_bind, ← (e x s hs).2, PMF.map_bind, PMF.bind_map]
    exact bind_congr_support _ fun r m => ih r.1 ((e x s hs).1 r m)

abbrev Held (N : ℕ) (long : Bool) := Fin N → Option (Key long × Pub)
abbrev Told := Vrf.Transparency.Says Octets keys.Label Bytes
def secretBytes (k : Key long × Pub) : Bytes := keyBytes k.1 ++ le 16 k.2.pair.1
theorem secretBytes_length (k : Key long × Pub) : (secretBytes k).length = keyBits long / 8 + 16 := by simp [secretBytes, keyBytes]
def sk (k : Key long × Pub) : Octets := .from (unbytes (secretBytes k)) (by
  rw [Rust.unbytes_length, secretBytes_length]; have := keyBits_range long; scalar_tac)
theorem bytes_sk (k : Key long × Pub) : bytes (sk k).val = secretBytes k := by simp [sk]
/-- The hashes in the key pair are those of the table. -/
def Good (g : Table cap) (k : Key long × Pub) : Prop := val g (readSecret long (bytes (sk k).val)) = some k
theorem good_secret (k : Key long) {n} (hn : n < 2 ^ 128) : Good g (val g (secret long k n)) := by
  have e8 : 8 * (keyBits long / 8) = keyBits long := by have := keyBits_eq long; omega
  have lt : numb Fin.val k < 2 ^ keyBits long := numb_lt Fin.val_injective Fin.is_lt k
  have p : (val g (secret long k n)).2.pair.1 = n := by
    simp only [secret, val_bind, val_map, (Bytes.val_pub ..).1, Nat.mod_eq_of_lt hn]
  have f : (val g (secret long k n)).1 = k := by simp only [secret, val_bind, val_map]
  rw [Good, bytes_sk, readSecret, if_pos (secretBytes_length _), val_map, secretBytes, p, f, List.drop_left' (by simp [keyBytes]), number_le,
    Nat.mod_eq_of_lt hn]
  refine congrArg (fun k => some (val g (secret long k n))) (funext fun j => ?_)
  rw [number_append, keyBytes, number_le, le_length, e8, Nat.mod_eq_of_lt lt]
  exact (bit_add lt _ _).trans ((if_pos j.2).trans (bit_numb Fin.val_injective k j))
def keyM (long : Bool) (j : ℕ) : Run cap (Key long × Pub) := do
  let a ← sample (unif (Key long × Word 127)); secret long a.1 (2 * a.2 + j.bodd.toNat)
theorem good_keyM (j) : ∀ k ∈ (fixed g (keyM long j)).support, Good g k := fun k m => by
  obtain ⟨a, -, m⟩ := (mem_fixed_bind g).1 m
  rw [(mem_fixed_val g (by exact noDraw_bind (noDraw_H _ _) fun _ => noDraw_map _ (noDraw_bind (noDraw_H _ _) fun _ =>
    noDraw_bind (noDraw_H _ _) fun _ => noDraw_bind (noDraw_H _ _) fun _ => trivial))).1 m]
  exact good_secret _ (by have := a.2.2; have := j.bodd.toNat_le; omega)
theorem unif_key : (unif (Fin (keyBits long / 8 + 16) → Fin 256)).map (fun b => ((bits Fin.val (number ((List.ofFn b).take (keyBits long / 8))),
    word 127 (number ((List.ofFn b).drop (keyBits long / 8)) / 2)) : Key long × Word 127)) = unif _ := by
  have e8 : 8 * (keyBits long / 8) = keyBits long := by have := keyBits_eq long; omega
  let f (b : Fin (keyBits long / 8 + 16) → Fin 256) : (Key long × Word 127) × Bool :=
    ((bits Fin.val (number ((List.ofFn b).take (keyBits long / 8))), word 127 (number ((List.ofFn b).drop (keyBits long / 8)) / 2)),
      (number ((List.ofFn b).drop (keyBits long / 8))).bodd)
  have bij : f.Bijective := (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => List.ofFn_injective (by
      have t (c : Fin (keyBits long / 8 + 16) → Fin 256) : numb Fin.val (f c).1.1 = number ((List.ofFn c).take (keyBits long / 8)) :=
        (Bytes.numb_bits Fin.val_injective (n := keyBits long) (fun i h => ⟨⟨i, h⟩, rfl⟩) Fin.is_lt _).trans
          (Nat.mod_eq_of_lt ((number_lt _).trans_eq (by rw [List.length_take, List.length_ofFn, min_eq_left (by omega), e8])))
      have d (c : Fin (keyBits long / 8 + 16) → Fin 256) : number ((List.ofFn c).drop (keyBits long / 8)) < 2 ^ 128 :=
        (number_lt _).trans_eq (by rw [List.length_drop, List.length_ofFn, Nat.add_sub_cancel_left])
      rw [← List.take_append_drop (keyBits long / 8) (.ofFn a), ← List.take_append_drop (keyBits long / 8) (.ofFn b),
        number_inj (by simp only [List.length_take, List.length_ofFn]) ((t a).symm.trans (e ▸ t b)),
        number_inj (by simp only [List.length_drop, List.length_ofFn]) (seedOf_inj (d a) (d b) (Prod.ext (congrArg Prod.snd e) (congrArg (·.1.2) e)))]), by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
      rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, mul_add, e8, mul_assoc, ← pow_succ, pow_add]; rfl⟩
  have := congrArg (PMF.map Prod.fst) (unif_map_equiv (.ofBijective f bij))
  rw [PMF.map_comp, unif_prod, PMF.map_bind] at this
  simp only [PMF.map_comp] at this
  exact this.trans ((congrArg _ (funext fun a => PMF.map_const _ _)).trans (PMF.bind_pure _))

/-- The back on the model's keys, with the prover pr. -/
def mid (pr : Key long × Pub → Key long × Pub → Told → Run cap (Option Bytes)) : (c : BackC N) → Held N long → Run cap (ReplyC cap c × Held N long)
  | .pass (.inl (.inl _)), s => pure ((), s)
  | .pass (.inl (.inr x)), s => pure (x, s)
  | .pass (.inr z), s => (·, s) <$> call z
  | .pub j _, s => (fun k => (writePub k.2, Function.update s j (some k))) <$> (s j).elim (keyM long j) pure
  | .label j _ x, s => (·, s) <$> (s j).elim (pure (.repeat _ 0#u8)) fun k => unlab <$> eval k (bytes x.val)
  | .key j, s => pure ((s j).map (keyBytes ·.1), s)
  | .prove σ j j' _, s => (·, s) <$> (s j).elim (pure none) fun k => (s j').elim (pure none) fun k' => pr k k' σ
def AllGood (g : Table cap) (s : Held N long) : Prop := ∀ j, ∀ k ∈ s j, Good g k
theorem good_new {s : Held N long} (hs : AllGood g s) (j) : ∀ k ∈ (fixed g ((s j).elim (keyM long j) pure)).support, Good g k := by
  cases e : s j with
  | none => exact good_keyM j
  | some k => exact fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ hs j k e
theorem mid_keeps {pr} (c : BackC N) {s : Held N long} (hs : AllGood g s) : ∀ r ∈ (fixed g (mid pr c s)).support, AllGood g r.2 := by
  have one {β} {f : β → ReplyC cap c} (p : Run cap β) : ∀ r ∈ (fixed g ((fun a => (f a, s)) <$> p)).support, AllGood g r.2 := fun r m => by
    rw [fixed_map] at m; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact hs
  rcases c with ((_ | x) | z) | j | _ | _ | _
  case pub =>
    intro r m
    rw [mid, fixed_map] at m; obtain ⟨k, a, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    intro i k' e
    dsimp only at e
    by_cases c : i = j
    · subst c; simp only [Function.update_self, Option.mem_def, Option.some.injEq] at e; exact e ▸ good_new hs i k a
    · rw [Option.mem_def, Function.update_of_ne c] at e; exact hs i k' e
  all_goals first | exact one _ | exact fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ hs
variable (h : ∀ long, Builds long)
def byServer (D : ℕ) (k k' : Key long × Pub) (σ : Told) : Run cap (Option Bytes) :=
  (ordered (sk k) (sk k') σ).elim (pure none) fun t => host h D (long, t)

section
variable [X : Ext] (V : Verifies g long) (E : Evaluates g long)
include E
theorem opened_good {k : Key long × Pub} (hk : Good g k) : ∃ u, IsSecret g long u k ∧
    ∀ {β} (f : keys.SecretKey → Result (Option β)), opened long (sk k) f = f u := by
  obtain ⟨r, er, m⟩ := spec_imp_exists (E.readSecret (sk k))
  rw [show val g (readSecret long _) = some k from hk] at m
  rcases r with u | _
  · obtain ⟨_, a, b⟩ := m; cases a
    exact ⟨u, b, fun f => by rw [opened, er, bind_tc_ok]; rfl⟩
  · cases m
theorem labelOf_eq {k : Key long × Pub} (hk : Good g k) (x) : labelOf long (sk k) x = some (unlab (val g (eval k (bytes x.val)))) := by
  obtain ⟨u, a, e⟩ := opened_good E hk
  obtain ⟨y, ey, m⟩ := spec_imp_exists (E.label _ asIs (bytes ·.val) x u k (fun _ => (spec_ok _).2 rfl) a)
  rw [labelOf, e, ey, map_ok, got_ok, ← m, unlab_lab]
theorem made_eq (j b) : made long j b = some (sk (val g (secret long (bits Fin.val (number ((List.ofFn b).take (keyBits long / 8))))
    (2 * word 127 (number ((List.ofFn b).drop (keyBits long / 8)) / 2) + j.bodd.toNat)))) := by
  have hb := Rust.bytes_unbytes (.ofFn b)
  have d : number ((List.ofFn b).drop (keyBits long / 8)) < 2 ^ 128 :=
        (number_lt _).trans_eq (by rw [List.length_drop, List.length_ofFn, Nat.add_sub_cancel_left])
  rw [made]
  generalize hs : unbytes (.ofFn b) = s at *
  have l : s.length = keyBits long / 8 + 16 := by simp [← hs]
  obtain ⟨⟨r, t⟩, e, -, m⟩ := spec_imp_exists (E.keygen _ tape s _ _ j.bodd _ _ (by simp [l]) (by simp [l])
    (draws_tape s (n := keyBits long / 8) (by omega)) (draws_tape _ (n := 16) (by simp [l])))
  rcases r with u | _
  swap; · cases m
  obtain ⟨k, ek, hk⟩ := m
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (E.writeSecret u k hk)
  simp only [e, bind_tc_ok, uncurry_apply_pair, opt, Option.elim_some, ev, got_ok]
  rw [List.take_of_length_le (l := s.drop _) (by simp [l]), Rust.bytes_take, Rust.bytes_drop, hb, keygen] at ek
  rw [word, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Option.some.inj ek]
  exact congrArg some (Slice.ext _ _ (Rust.bytes_injective (by rw [bytes_sk]; simpa [secretBytes, keyBytes] using hv)))
include V
theorem publicOf_eq {k : Key long × Pub} (hk : Good g k) : publicOf long (sk k) = some (writePub k.2) := by
  obtain ⟨u, a, e⟩ := opened_good E hk
  obtain ⟨v, ev, m⟩ := spec_imp_exists (V.writePub _ _ a.pub)
  simp only [publicOf, e, keys.SecretKey.public_key, bind_tc_ok, ev, got_ok, m]
theorem back_eq (c : BackC N) {s : Held N long} (hs : AllGood g s) :
    (fixed g (mid (byServer h D) c s)).map (fun r => (r.1, fun j => (r.2 j).map sk)) =
      fixed g ((back long c fun j => (s j).map sk).via fun | .inl z => call z | .inr o => host h D o) := by
  rcases c with ((_ | x) | z) | ⟨j, _⟩ | ⟨j, _, x⟩ | j | ⟨σ, j, j', _⟩
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · have (p : PMF (Key long × Pub)) (m : ∀ k ∈ p.support, Good g k) : (p.map fun k => (writePub k.2, Function.update s j (some k))).map
        (fun r => (r.1, fun j => (r.2 j).map sk)) = (p.map (some ∘ sk)).map fun k => ((k.bind (publicOf long)).getD [],
          Function.update (fun j => (s j).map sk) j k) := by
      rw [PMF.map_comp, PMF.map_comp]
      refine bind_congr_support _ fun k a => congrArg PMF.pure (Prod.ext ?_ (funext fun i => ?_))
      · simp [publicOf_eq V E (m k a)]
      · by_cases c : i = j <;> simp [c]
    rw [mid, back, via_map, fixed_map, fixed_map, this _ (good_new hs j)]
    congr 1
    cases s j with
    | some k => exact PMF.pure_map ..
    | none =>
      simp only [Option.map_none, Option.elim_none, via_map, via_sample, fixed_map, keyM, fixed_bind, Vrf.Hash.fixed_sample]
      rw [← unif_key, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun b => ?_)
      rw [Function.comp_apply, Function.comp_apply, made_eq E, fixed_eq_val g, PMF.pure_map]; rfl
      exact noDraw_bind (noDraw_H _ _) fun _ => noDraw_map _ (noDraw_bind (noDraw_H _ _) fun _ =>
        noDraw_bind (noDraw_H _ _) fun _ => noDraw_bind (noDraw_H _ _) fun _ => trivial)
  · rw [mid, back]
    cases e : s j with
    | none => exact PMF.pure_map ..
    | some k =>
      simp only [Option.elim_some, Option.map_some, Option.bind_some, labelOf_eq E (hs j k e), fixed_map, Option.getD_some]
      rw [fixed_eq_val g (p := eval ..) (noDraw_map _ (noDraw_input _)), PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · refine (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext ?_ rfl))
    dsimp only
    cases s j with
    | none => rfl
    | some k => rw [Option.map_some, Option.map_some, Option.map_some, bytes_sk, secretBytes, List.take_left' (by simp [keyBytes])]
  · rw [mid, back, via_map, fixed_map, fixed_map, PMF.map_comp]
    congr 1
    cases s j; · rfl
    cases s j'; · rfl
    simp only [Option.elim_some, Option.map_some, Option.bind_some, byServer]
    cases ordered _ _ σ
    · rfl
    · simp only [Option.elim_some, via_call]
end
/-- The game as a program of the model. -/
def played [NeZero N] (pr : Key long × Pub → Key long × Pub → Told → Run cap (Option Bytes)) (cut : Rows keys.Label → List (Rows keys.Label)) (b : Bool) (A : Spy cap N) : Run cap Prop :=
  (·.1.1) <$> (run cut b A).serve (mid pr) fun _ => none
theorem code_eq [NeZero N] [X : Ext] (V : Verifies g long) (E : ∀ long, Evaluates g long) (P : ∀ long, Proves g long) (Ro : ∀ long, Rotates g long)
    (cut b) (A : Spy cap N) : fixed g (directory long D cut X b A) = fixed g (played (byServer (long := long) h D) cut b A) := by
  rw [directory, serving, fixed_via (b := fun | .inl z => call z | .inr o => host h D o) (fun | .inl _ => rfl | .inr o => fixed_host h E P Ro o),
    via_map, via_serve, played, fixed_map, fixed_map]
  have := fixed_abs g g (fun (s : Held N long) j => (s j).map sk) (h := mid (byServer h D))
    (h' := fun c s => (back long c s).via fun | .inl z => call z | .inr o => host h D o) (fun c s hs => ⟨mid_keeps c hs, back_eq h V (E long) c hs⟩) (run cut b A)
    (s := fun _ => none) nofun
  exact (congrArg _ this.symm).trans (PMF.map_comp ..)
end VrfRefine.Rotatable.Play
