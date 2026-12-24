import VrfRefine.AsconRing.Proof.GamesCodeRing
/-! # The crate has the laws of the model -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core Common
open Vrf.Vole (val Ops)
variable {g : (z : _) → Hashes z} {l : List Block} {R : Fin 1024 → Block}
theorem write_none (x m π) (h : rings.ring l = none ∨ π = none) : val g (strings.write l x m π) = empty := by
  dsimp only [strings]
  split
  · rename_i e; simp [e] at h
  · rfl
theorem write_some (e : rings.ring l = some R) (x m v π) : val g (strings.write l x m (some (v, π))) =
    encode (v, π, .ofNat 7 (val (tables g).g (ground ((tables g).st R x m v) π))) := by
  dsimp only [strings]
  rw [e, ground_eq]
  exact tagged_val g (fun e => encode (v, π, .ofNat 7 e)) _ _
theorem model_verify (e : rings.ring l = some R) (x m v π) : val g (model.verify l x m (some (v, π))) =
    if val (tables g).g (W.ops.verify ((tables g).st R x m v) π) = true then some ((tables g).out x v) else none :=
  verify_val g e x m v π
theorem model_prove (e : rings.ring l = some R) (k x m) : fixed g (model.prove k l x m ()) = (unif (Fin 60 → Fin 256)).map fun c =>
    (some (((tables g).prove k R x m (last R ((tables g).pk k)) (Code.number (.ofFn c))).map ((tables g).value k x, ·)), ()) := by
  simp only [prove_made]
  exact (prove_law g e k x m).trans ((congrArg (PMF.map _) (unif_any.trans unif_coins.symm)).trans (PMF.map_comp ..))
theorem read_eq {b : Slice U8} {d} (e : decode (bytes b.val) = d) : strings.read b = d.map fun d => (d.1, d.2.1) := e ▸ rfl
theorem verify_got {X : Ext} {u T} (H : Verifies u T) (hX : Computes X u T) {r} (hr : Loaded X r R) (x m π) :
    ((got (verifyBytes ⟨u, r, x, m⟩ π)).bind unwrap).map out = T.verify R (input x) (bytes m.val) (bytes π.val) := by
  obtain ⟨y | y, e, h⟩ := spec_imp_exists (H ⟨u, r, x, m⟩ R π rfl hX hr) <;> rw [e, got_ok]
  exacts [h.symm, h.1.symm]
variable (h : Single) {X : Ext} {u} (hX : Computes X u (tables g))
include h hX
theorem code_verify (l) (x m π : Slice U8) (a : (code X u).verify l x m π ≠ none ∨
      val g (strings.write (l.map strings.pk) (input x) (bytes m.val) (strings.read π)) = π) :
    (code X u).verify l x m π = val g (model.verify (l.map strings.pk) (input x) (bytes m.val) (strings.read π)) := by
  obtain ⟨P, H⟩ := h X
  rw [show (code X u).verify l x m π = (onRing X u l x m (verifyBytes · π)).map out from rfl] at a ⊢
  rcases onRing_cases P (H u _).2.2.2 hX l x m with ⟨r, R, hr, e, -, o⟩ | ⟨e, o⟩
  · rw [o, verify_got (H u _).1 hX hr, Tables.verify] at a ⊢
    rcases d : decode (bytes π.val) with _ | ⟨v, p, s⟩ <;> rw [read_eq d] at a ⊢
    · exact (verify_none g _ _ _ (.inr rfl)).symm
    · rw [d] at a
      rw [Option.map_some, Option.bind_some] at a ⊢
      refine (if_congr ⟨And.left, fun c => ⟨c, ?_⟩⟩ rfl rfl).trans (model_verify e _ _ v p).symm
      rcases a with a | a
      · by_contra n; exact a (if_neg fun w => n w.2)
      · replace a := (write_some e _ _ v p).symm.trans a
        rw [encode] at a
        split at a
        · rename_i w
          have := w.choose_spec
          rw [a, d] at this
          rw [(Prod.mk.inj (Prod.mk.inj (Option.some.inj this)).2).2, BitVec.toNat_ofNat, ground_eq]
          exact (Nat.mod_eq_of_lt (ground_lt c)).symm
        · rw [← a, decode_empty] at d; cases d
  · rw [o]; exact (verify_none g _ _ _ (.inl e)).symm
theorem code_key (s) : strings.pk (((got do
      let k ← secret s; let p ← k.public_key; keys.PublicKey.to_bytes p).map fun b => Rust.fixed 40 b.val).getD 0) =
    (tables g).pk (strings.sk s) := by
  obtain ⟨P, H⟩ := h X
  obtain ⟨k, e, a, b⟩ := secret_read' P s
  obtain ⟨p, e', c⟩ := spec_imp_exists ((H u _).2.2.1 k b hX).1
  obtain ⟨y, e'', d⟩ := spec_imp_exists (P.2.2.1 p)
  have := P.2.1 y
  rw [d, spec_ok] at this
  rw [e, bind_tc_ok, e', bind_tc_ok, e'', got_ok, ← a, ← c, this.1]
  exact congrArg (fun b => block (Code.number b) 0) (ofFn_fixed 40 _ y.property)
theorem code_prove (s l) (x m : Slice U8) (hl : (tables g).pk (strings.sk s) ∈ l.map strings.pk) :
    ((code X u).prove s l x m ()).map (fun r => (r, r.1.map strings.read, r.2)) =
      (fixed g (model.prove (strings.sk s) (l.map strings.pk) (input x) (bytes m.val) ())).map fun r =>
        ((r.1.map fun π => val g (strings.write (l.map strings.pk) (input x) (bytes m.val) π), r.2), r) := by
  obtain ⟨P, H⟩ := h X
  have z : strings.read empty = none := read_eq decode_empty
  refine (PMF.map_comp ..).trans ?_
  rcases onRing_cases P (H u _).2.2.2 hX l x m with ⟨r, R, hr, e, f, o⟩ | ⟨e, o⟩
  · refine Eq.trans ?_ ((congrArg (PMF.map _) (model_prove e _ _ _)).trans (PMF.map_comp ..)).symm
    refine congrArg (PMF.map · _) (funext fun c => ?_)
    obtain ⟨k, ek, a, b⟩ := secret_read' P s
    obtain ⟨y, ey, w⟩ := spec_imp_exists ((H u _).2.1 k ⟨u, r, x, m⟩ R (arr 60#usize c) b rfl hX hr)
    rw [bnum_arr 60#usize c, a] at w
    dsimp only at w
    simp only [Function.comp, o, ek, bind_tc_ok, ey, got_ok, Option.map_some]
    rcases y with y | y
    · obtain ⟨i, p, t, ⟨i1, i2⟩, w1, w2, w3⟩ := w
      rw [← to_slice_val] at w2
      have := write_some (g := g) e (input x) (bytes m.val) ((tables g).value (strings.sk s) (input x)) p
      rw [w3, BitVec.ofNat_toNat, BitVec.setWidth_eq, encode_eq P w2] at this
      rw [← eq_last i1 i2]; erw [w1]
      exact congrArg₂ (fun a t => ((some a, ()), some t, ())) this.symm (read_eq w2)
    · rcases w with ⟨-, w⟩ | ⟨-, i, ⟨i1, i2⟩, w⟩
      · obtain ⟨i, hi⟩ := (List.mem_ofFn' ..).1 (f ▸ hl)
        exact (w i hi).elim
      · rw [← eq_last i1 i2]; erw [w]
        exact congrArg₂ (fun a t => ((some a, ()), some t, ())) (write_none _ _ _ (.inr rfl)).symm z
  · erw [prove_none g e]
    rw [PMF.pure_map, ← PMF.map_const (unif (Fin 60 → Fin 256))]
    refine congrArg (PMF.map · _) (funext fun c => ?_)
    simp only [Function.comp, o, Function.const, Option.map_some, write_none _ _ _ (.inr rfl)]
    exact congrArg (fun t => ((some empty, ()), some t, ())) z
omit hX in
theorem code_fits {g X u} (hX : Computes X u (tables g)) : strings.Fits (code X u) g where
  keygen := by
    refine Eq.trans ?_ ((keygen_law g).trans ((congrArg (PMF.map _) unif_sk.symm).trans (PMF.map_comp ..))).symm
    exact (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun s => Prod.ext (code_key h hX s) rfl))
  eval s x := by
    obtain ⟨P, H⟩ := h X
    obtain ⟨k, e, a, b⟩ := secret_read' P s
    obtain ⟨y, e', c⟩ := spec_imp_exists (((H u _).2.2.1 k b hX).2 x)
    refine Eq.trans ?_ (eval_val g _ _).symm
    dsimp only [code]
    rw [e, bind_tc_ok, e', got_ok, Option.map_some, c, a]; rfl
  prove k hk l hl x m _ := by
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
    exact code_prove h hX s l x m (code_key h hX s ▸ List.mem_map_of_mem hl)
  sound l x m π n := code_verify h hX l x m π (.inl n)
  verify l x m π e := code_verify h hX l x m π (.inr e)
omit hX in
theorem accepts_of (small : setup.Small) : Accepts := fun X u T k s R c b hs hX hr => by
  obtain ⟨P, H⟩ := h X
  refine spec_mono ((H u T).2.1 k s R c b hs hX hr) fun r w y e => ?_
  subst e
  obtain ⟨i, p, t, ⟨i1, -⟩, w1, w2, w3⟩ := w
  refine spec_mono (((H u T).2.2.1 k b hX).2 s.input) fun z hz => ?_
  obtain ⟨r, e, v⟩ := spec_imp_exists ((H u T).1 s R y.to_slice hs hX hr)
  have : T.verify R (input s.input) (bytes s.message.val) (bytes y.to_slice.val) = some (out z) := by
    rw [Tables.verify, to_slice_val, w2, Option.bind_some, hz]
    exact if_pos ⟨made_accepted small (s := T.st R _ _ _) i1 rfl ((prove_made ..).symm.trans w1), w3⟩
  rw [this] at v
  rcases r with r | r
  · rw [e, Aeneas.Std.Array.ext _ _ ((fixed_inj z.property r.property).1 (Option.some.inj v))]
  · cases v.1
end VrfRefine.AsconRing
