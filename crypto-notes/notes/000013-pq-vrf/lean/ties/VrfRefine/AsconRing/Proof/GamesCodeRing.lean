import VrfRefine.AsconRing.Proof.GamesCodeBits
import VrfRefine.AsconRing.Proof.GamesCodeModel
import VrfRefine.AsconRing.Proof.GamesFits
/-! # Strings, rings and tables -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core Common
open Vrf.Vole (val Ops)
/-- The claims on single calls. -/
def Single : Prop := ∀ X : Ext, Parses ∧ ∀ u T, Verifies u T ∧ Proves u T ∧ Evaluates u T ∧ Loads u T
theorem strings_exact : strings.Exact where
  pk := pk_bij
  sk := sk_bij
  inp a b h := Slice.ext _ _ (bytes_injective (congrArg Subtype.val h))
  msg a b h := Slice.ext _ _ (bytes_injective h)
  write l x m π := by
    dsimp only [strings]
    split
    · exact tagged_plain _ _ _
    · trivial
  eval := eval_plain
  verify := verify_plain
theorem got_ok {α : Type} (a : α) : got (ok a) = some a := by
  rw [got, dif_pos ⟨a, rfl⟩]; exact congrArg some (ok_injective (Exists.choose_spec (p := fun b => ok a = ok b) ⟨a, rfl⟩)).symm
theorem got_fail {α : Type} (e) : got (fail e : Result α) = none := dif_neg fun ⟨_, h⟩ => fail_not_ok h
theorem ground_eq : Code.ground = setup.ground In Bytes := by
  funext s π
  refine congrArg (_ >>= ·) (funext fun σ => congrArg (_ >>= ·) (funext fun y => ?_))
  rcases y with _ | ⟨_, _⟩ <;> rfl
theorem prove_made (T : Tables) (k R x m i n) : T.prove k R x m i n =
    W.ops.made T.g (T.st R x m (T.value k x), (), fun _ _ => ()) (honestWires (T.H none) (T.H (some x)) k i) (coins n).1 (coins n).2 :=
  Ops.val_coined T.g W.ops _ _ _ _ unseeded fun _ => rfl
theorem decode_empty : decode (bytes empty.val) = none := by rw [decode, if_neg fun h => by cases h.1]
theorem ring_of {N : ℕ} {O} {l : List Block} {R : Fin N → Block} (e : List.ofFn R = l) : (Vrf.Ring.table O Block N).spelled l = some R := by
  rw [Members.spelled, dif_pos ⟨R, e⟩]
  exact congrArg some (List.ofFn_injective ((Exists.choose_spec (p := fun g => List.ofFn g = l) ⟨R, e⟩).trans e.symm))
theorem ring_none {N : ℕ} {O} {l : List Block} (h : l.length ≠ N) : (Vrf.Ring.table O Block N).spelled l = none :=
  dif_neg fun ⟨_, e⟩ => h (e ▸ List.length_ofFn)
theorem eq_last {N : ℕ} [NeZero N] {R : Fin N → Block} {v i} (h : R i = v) (h' : ∀ j > i, R j ≠ v) : i = last R v :=
  le_antisymm (Finset.le_sup (f := id) (by simp [h])) (Finset.sup_le fun j hj => not_lt.1 fun c => h' j c (by simpa using hj))
theorem ofFn_bang {α β : Type} [Inhabited α] {N : ℕ} {v : List α} (h : v.length = N) (f : α → β) :
    List.ofFn (fun i : Fin N => f v[i.val]!) = v.map f := by
  subst h; exact List.ext_getElem (by simp) fun i _ _ => by simp at *
theorem bnum_arr (N f) : bnum (arr N f).val = Code.number (.ofFn f) := congrArg _ (bytes_arr N f)
variable {X : Ext} (P : Parses)
include P
theorem encode_eq {b : Slice U8} {d} (h : decode (bytes b.val) = some d) : encode d = b := by
  rw [encode, dif_pos ⟨b, h⟩]
  exact Slice.ext _ _ (bytes_injective (P.2.2.2.2.2 _ _ _ (Exists.choose_spec (p := fun b : Slice U8 => decode (bytes b.val) = some d) ⟨b, h⟩) h))
theorem keys_read (l : List strings.PK) :
    ∃ v, l.mapM (fun b => keys.PublicKey.from_bytes (arr 40#usize b)) = ok v ∧ v.map state = l.map strings.pk := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons b l ih =>
    obtain ⟨v, e, h⟩ := ih
    obtain ⟨k, e', h', -⟩ := spec_imp_exists (P.2.1 (arr 40#usize b))
    exact ⟨k :: v, by rw [List.mapM_cons, e, e', bind_tc_ok, bind_tc_ok]; rfl, by rw [List.map_cons, h, h', bnum_arr 40#usize b]; rfl⟩
theorem secret_read' (s : strings.SK) : ∃ k, secret s = ok k ∧ key k = strings.sk s ∧ k.k3.val < 2 ^ 32 := by
  obtain ⟨k, e, h, h', -⟩ := spec_imp_exists (P.1 (arr 20#usize s))
  exact ⟨k, e, by rw [h, bnum_arr 20#usize s]; rfl, h'⟩
theorem onRing_cases {u T} (H : Loads u T) (hX : Computes X u T) (l x m) :
    (∃ r R, Loaded X r R ∧ rings.ring (l.map strings.pk) = some R ∧ List.ofFn R = l.map strings.pk ∧
      ∀ α k, onRing (α := α) X u l x m k = (got (k ⟨u, r, x, m⟩)).bind unwrap) ∨
    rings.ring (l.map strings.pk) = none ∧ ∀ α k, onRing (α := α) X u l x m k = none := by
  obtain ⟨v, e, h⟩ := keys_read P l
  have n : v.length = (l.map strings.pk).length := by rw [← h, List.length_map]
  simp only [onRing, e, bind_tc_ok]
  by_cases c : v.length ≤ Usize.max
  · simp only [dif_pos c, bind_tc_ok]
    obtain ⟨r | x, e', h'⟩ := spec_imp_exists (H (.from v c) hX) <;> simp only [e', bind_tc_ok]
    · have s : v.length = 1024 := by
        obtain ⟨_, a, b⟩ := spec_imp_exists h'.2
        have := h'.1.size
        cases ok_injective a
        simpa [alloc.vec.Vec.deref, this] using (congrArg (·.val.length) b).symm
      have := (ofFn_bang s state).trans h
      rw [Slice.from_val] at h'
      exact .inl ⟨r, _, h'.1, ring_of this, this, fun _ _ => rfl⟩
    · rw [Slice.from_val] at h'
      exact .inr ⟨ring_none (n ▸ h'.1), fun _ _ => by rw [got_ok]; rfl⟩
  · have := @usize_big
    exact .inr ⟨ring_none (n ▸ show v.length ≠ 1024 by omega), fun _ _ => by rw [dif_neg c, bind_tc_fail, got_fail]; rfl⟩
end VrfRefine.AsconRing
