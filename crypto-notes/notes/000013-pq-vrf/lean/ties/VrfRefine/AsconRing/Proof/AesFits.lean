import VrfRefine.AsconRing.Proof.AesRoutes
/-! # The claim Routes -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core Common
open Vrf.Vole (val Ops)
variable {Z : Type} {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] {ρ : (z : design.Z) → Prog Z R (design.RZ z)}
  (hρ : ∀ z, NoDraw (ρ z)) {t : (y : _) → Reach ρ y} {X : Ext} {u : params.Suite}
theorem tablesOf_eq : tablesOf ρ t = tables (beneath t) := by
  refine congrArg tables (funext fun z => ?_)
  rcases z with (_ | _) | _ <;> rfl
include hρ in
theorem spelt_exact : (spelt ρ).Exact :=
  ⟨strings_exact.pk, strings_exact.sk, strings_exact.inp, strings_exact.msg, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
    spots_plain hρ⟩
theorem spelt_read {b : Slice U8} {d} (e : decode (bytes b.val) = d) : (spelt ρ).read b = d.map fun d => (d.1, d.2.1, d.2.2.toNat) := e ▸ rfl
variable (hX : Computes X u (tables (beneath t)))
include hX
theorem spelt_verify (l) (x m π : Slice U8) : (code X u).verify l x m π =
    val t (((ringsOn ρ).vrf Out).verify (l.map strings.pk) (input x) (bytes m.val) ((spelt ρ).read π)) := by
  obtain ⟨P, H⟩ := single X
  rw [show (code X u).verify l x m π = (onRing X u l x m (verifyBytes · π)).map out from rfl]
  rcases onRing_cases P (H u _).2.2.2 hX l x m with ⟨r, G, hr, e, -, o⟩ | ⟨e, o⟩
  · rw [o, verify_got (H u _).1 hX hr, Tables.verify]
    rcases d : decode (bytes π.val) with _ | ⟨v, p, s⟩ <;> rw [spelt_read d]
    · exact (spots_none t _ _ _ (.inr rfl)).symm
    · rw [Option.map_some, Option.bind_some, ground_eq]
      exact (spots_verify t e _ _ v p _).symm
  · rw [o]; exact (spots_none t _ _ _ (.inl e)).symm
include hρ
theorem spelt_prove (s l) (x m : Slice U8) (hl : (tables (beneath t)).pk (strings.sk s) ∈ l.map strings.pk) :
    ((code X u).prove s l x m ()).map (fun r => (r, r.1.map (spelt ρ).read, r.2)) =
      (fixed t (((ringsOn ρ).vrf Out).prove (strings.sk s) (l.map strings.pk) (input x) (bytes m.val) ())).map fun r =>
        ((r.1.map fun π => val t ((spelt ρ).write (l.map strings.pk) (input x) (bytes m.val) π), r.2), r) := by
  obtain ⟨P, H⟩ := single X
  have z : (spelt ρ).read empty = none := spelt_read decode_empty
  refine (PMF.map_comp ..).trans ?_
  rcases onRing_cases P (H u _).2.2.2 hX l x m with ⟨r, G, hr, e, f, o⟩ | ⟨e, o⟩
  · refine Eq.trans ?_ ((congrArg (PMF.map _) ((spots_prove hρ t e _ _ _).trans
      ((congrArg (PMF.map _) (model_prove e _ _ _)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)).symm
    refine congrArg (PMF.map · _) (funext fun c => ?_)
    obtain ⟨k, ek, a, b⟩ := secret_read' P s
    obtain ⟨y, ey, w⟩ := spec_imp_exists ((H u _).2.1 k ⟨u, r, x, m⟩ G (arr 60#usize c) b rfl hX hr)
    rw [bnum_arr 60#usize c, a] at w
    dsimp only at w
    simp only [Function.comp, o, ek, bind_tc_ok, ey, got_ok]
    rcases y with y | y
    · obtain ⟨i, p, s', ⟨i1, i2⟩, w1, w2, w3⟩ := w
      rw [← to_slice_val] at w2
      rw [ground_eq] at w3
      rw [← eq_last i1 i2]; erw [w1]
      have key (v) (n : ℕ) (e : n = s'.toNat) (d : decode (bytes y.to_slice.val) = some (v, p, s')) :
          ((some y.to_slice, ()), some ((spelt ρ).read y.to_slice), ()) =
            ((some (encode (v, p, .ofNat 7 n)), ()), some (some (v, p, n)), ()) := by
        rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq, encode_eq P d, spelt_read d]; rfl
      exact key _ _ w3 w2
    · rcases w with ⟨-, w⟩ | ⟨-, i, ⟨i1, i2⟩, w⟩
      · obtain ⟨i, hi⟩ := (List.mem_ofFn' ..).1 (f ▸ hl)
        exact (w i hi).elim
      · rw [← eq_last i1 i2]; erw [w]
        exact congrArg (fun t => ((some empty, ()), some t, ())) z
  · erw [spots_idle t e]
    rw [PMF.pure_map, ← PMF.map_const (unif (Fin 60 → Fin 256))]
    refine congrArg (PMF.map · _) (funext fun c => ?_)
    simp only [Function.comp, o, Function.const, Option.map_some]
    exact congrArg (fun t => ((some empty, ()), some t, ())) z
omit hX in
theorem spelt_fits (h : Computes X u (tablesOf ρ t)) : (spelt ρ).Fits (crateCode ρ X u) t := by
  rw [tablesOf_eq] at h
  have f := code_fits single h
  refine ⟨f.keygen, f.eval, fun k hk l hl x m _ => ?_, fun l x m π _ => spelt_verify h l x m π, fun l x m π _ => spelt_verify h l x m π⟩
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
  exact spelt_prove hρ h s l x m (code_key single h s ▸ List.mem_map_of_mem hl)
omit hX hρ in
theorem routes : Routes := fun _ _ _ _ _ hρ =>
  ⟨Wire.lifts fun _ _ _ _ => trivial, fun _ _ _ h => Wire.carries (spelt_exact hρ) (spelt_fits hρ h)⟩
end VrfRefine.AsconRing
