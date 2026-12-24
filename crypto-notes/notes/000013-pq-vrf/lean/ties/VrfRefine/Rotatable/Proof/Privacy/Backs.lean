import VrfRefine.Rotatable.Proof.Privacy.Prover
/-! # The two backs, call by call -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Vrf.Math (F320)
open Rust (bytes unbytes)
open Vrf.Nizk
open Vrf.Core (left)
variable {cap N D t c : ℕ} {α β : Type} {long : Bool} (h : ∀ long, Builds long)

theorem serve_mapM {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) {k : (x : Q) → σ → Prog Z V (R x × σ)} {f : α → Prog Q R β}
    {μ : α → PMF β} {s : σ} (l : List α) (e : ∀ x ∈ l, fixed g ((f x).serve k s) = (μ x).map (·, s)) :
    fixed g ((l.mapM f).serve k s) = (l.mapM μ).map (·, s) := by
  induction l with
  | nil => exact (PMF.pure_map (·, s) []).symm
  | cons x l ih =>
    rw [List.mapM_cons, List.mapM_cons, serve_seq, fixed_bind, e x (.head _), PMF.bind_map]
    refine .trans (congrArg _ (funext fun a => ?_)) (PMF.map_bind ..).symm
    rw [Function.comp_apply, serve_seq, fixed_bind, ih fun y m => e y (.tail _ m), PMF.bind_map]
    exact .trans (congrArg _ (funext fun b => (PMF.pure_map (·, s) (a :: b)).symm)) (PMF.map_bind ..).symm
theorem serve_vals {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) {k : (x : Q) → σ → Prog Z V (R x × σ)} {f : α → Prog Q R β}
    {v : α → β} {s : σ} (l : List α) (e : ∀ x, fixed g ((f x).serve k s) = .pure (v x, s)) :
    fixed g ((l.mapM f).serve k s) = .pure (l.map v, s) := by
  rw [serve_mapM g (μ := fun x => .pure (v x)) l fun x _ => (e x).trans (PMF.pure_map (·, s) (v x)).symm,
    show (l.mapM fun x => PMF.pure (v x)) = PMF.pure (l.map v) from List.mapM_pure, PMF.pure_map]

abbrev Lab (long : Bool) := Alternating.labelling (S := Word 127) (Nets.E (long := long))
abbrev Sys (D t c : ℕ) (long : Bool) := (system (cap := cap) h D t c).comap (sizeHom long) id fun _ w => (Vrf.Nizk.pick long w).getD (0, 0)
variable (w : (c : WQ) → WR cap c) (hc : 320 ≤ cap)
/-- The label of a name. -/
def lbl (k : Key long × Pub) (x : Octets) : F320 := (keys long).label k.1 k.2 (w (.inl (.inr x)))
def Fine (s : Held N long) : Prop := ∀ j, ∀ k ∈ s j, (keys long).opens k.2 k.1 ∧ k.2.odd = j.val.bodd
theorem fixed_own (p : Run cap α) (q : p.Calls isKey 0) : fixed w (own p) = fixed (tableOf w) p :=
  (fixed_thru w (h := fun z => call (Sum.inr z)) (fun _ => noDraw_call _) p).trans (fixed_off (fun _ e => (tableOf_off w e).symm) q)
include hc
theorem val_input (x : Octets) : val (tableOf w) (input (bytes x.val)) = w (.inl (.inr x)) := by
  have e : ∃ o : Octets, bytes o.val = bytes x.val := ⟨x, rfl⟩
  rw [input, val_map, tableOf_low hc w (z := .input _) (dif_pos e), show e.choose = x from Slice.ext _ _ (Rust.bytes_injective e.choose_spec)]; rfl
theorem val_secret (k : Key long) (o : Bool) (s : Word 127) : val (tableOf w) (secret long k (2 * s + o.toNat)) =
    let u : F320 := w (.inl (.inl (.inl (o, s)))); let a : F320ˣ × F320 := w (.inl (.inl (.inr ((o, s), Nets.E k u))))
    (k, ⟨o, s, Nets.E k u, u, a.1, a.2⟩) := by
  have lt : 2 * s.val + o.toNat < 2 ^ 128 := by have := s.2; have := o.toNat_le; omega
  have b : (2 * s.val + o.toNat).bodd = o := by cases o <;> simp
  have d : word 127 ((2 * s.val + o.toNat) / 2) = s := by
    rw [show _ / 2 = s.val by have := o.toNat_le; omega]; exact word_self s
  have e : seedOf (2 * s.val + o.toNat) = (o, s) := Prod.ext b d
  generalize 2 * s.val + o.toNat = n at *
  have a₁ : el (val (tableOf w) (H 320 (.seed n))) = w (.inl (.inl (.inl (o, s)))) := by
    rw [tableOf_low hc w (z := .seed _) (if_pos lt), e]; rfl
  have a₂ (c : F320) : el (val (tableOf w) (H 320 (.alpha (n, num320 c)))) = ((w (.inl (.inl (.inr ((o, s), c)))) : F320ˣ × F320).1 : F320) := by
    rw [tableOf_low hc w (z := .alpha (n, num320 c)) (if_pos ⟨lt, num320_lt' _⟩), val_map, e, el_num320]; rfl
  have a₃ (c : F320) : el (val (tableOf w) (H 320 (.beta (n, num320 c)))) = (w (.inl (.inl (.inr ((o, s), c)))) : F320ˣ × F320).2 := by
    rw [tableOf_low hc w (z := .beta (n, num320 c)) (if_pos ⟨lt, num320_lt' _⟩), val_map, e, el_num320]; rfl
  simp only [secret, pub, val_bind, val_map, val_pure, Nat.mod_eq_of_lt lt, a₁, a₂, a₃, b, d, Units.ne_zero, _root_.dite_false, Units.mk0_val]
theorem key_eq (j : ℕ) (s : Option (Key long × Pub)) :
    fixed w (left (left ((Lab long).key j s))) = fixed (tableOf w) (s.elim (keyM long j) pure) := by
  rcases s with _ | k
  swap; · exact Eq.refl (PMF.pure k)
  simp only [Labelling.key, Alternating.labelling, Option.elim_none, left, via_bind, via_sample, via_call, via_pure, keyM, fixed_bind, Vrf.Hash.fixed_sample]
  rw [unif_prod, PMF.bind_bind]
  refine congrArg _ (funext fun k => ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun s => ?_)
  rw [Function.comp_apply, fixed_eq_val (tableOf w) (p := secret ..) (noDraw_bind (noDraw_H _ _) fun _ => noDraw_map _ (noDraw_bind (noDraw_H _ _) fun _ =>
    noDraw_bind (noDraw_H _ _) fun _ => noDraw_bind (noDraw_H _ _) fun _ => trivial)), val_secret w hc,
    fixed_eq_val w (noDraw_call _), PMF.pure_bind, fixed_eq_val w (noDraw_call _), PMF.pure_bind]
  rfl
omit hc in
theorem key_fine {s : Held N long} (f : Fine s) (j : Fin N) : ∀ k ∈ (fixed w (left (left ((Lab long).key j (s j))))).support,
    Fine (Function.update s j (some k)) := fun k m i k' e => by
  by_cases c : i = j
  · subst c
    rw [Option.mem_def, Function.update_self, Option.some.injEq] at e; subst e
    cases e : s i with
    | none => rw [e] at m; exact Vrf.Math.fixed_leaves w (leaves_via (leaves_via ((Lab long).honest i) _) _) k m
    | some u => rw [e] at m; exact (PMF.mem_support_pure_iff ..).1 m ▸ f i u e
  · rw [Option.mem_def, Function.update_of_ne c] at e; exact f i k' e
variable {s : Held N long} {j j' : Fin N} {k k' : Key long × Pub} (e : s j = some k)
include e
omit hc in
theorem label_real (l x) : fixed w ((Lab long).realBack (Sys h D t c long) (.label j l x) s) = .pure (lbl w k x, s) := by
  rw [Labelling.realBack, e]; rfl
theorem label_mid {pr} (l x) : fixed (tableOf w) (mid pr (.label j l x) s) = .pure (unlab (lbl w k x), s) := by
  rw [mid, e, Option.elim_some, eval, fixed_eq_val _ (noDraw_map _ (noDraw_map _ (noDraw_map _ (noDraw_input _)))), val_map, val_map, val_map,
    val_input w hc]; rfl
omit hc in
theorem prove_real (e' : s j' = some k') (σ l) : fixed w ((Lab long).realBack (Sys h D t c long) (.prove σ j j' l) s) =
    (fixed (tableOf w) ((Sys h D t c long).prove σ (k.1, k'.1))).map (·, s) := by
  rw [Labelling.realBack, e, e']; exact (fixed_map ..).trans (congrArg _ (fixed_own w _ (quiet h D t c _ _)))
theorem prove_direct (o : (keys long).opens k.2 k.1) (p) (xs : List Octets) (l) :
    fixed (tableOf w) (mid (byModel h D t c) (.prove (.direct p (xs.map fun x => (x, unlab (lbl w k x)))) j j l) s) =
      ((fixed (tableOf w) ((Sys h D t c long).prove (.direct k.2 (xs.map fun x => (w (.inl (.inr x)), lbl w k x))) (k.1, k.1))).map
        (Option.map (before (xs.map (lbl w k)) ++ ·))).map (·, s) := by
  rw [mid, e, Option.elim_some, Option.elim_some, fixed_map, byModel, fixed_bind_val _ (noDraw_claimOf ..), proved]
  rcases xs with _ | ⟨x, xs⟩
  · rw [if_pos (by exact (rel_iff (.key k.2) (k.1, k.1)).2 ⟨o, rfl, nofun⟩), fixed_map]; rfl
  · have : val (tableOf w) (claimOf k k (.direct p ((x :: xs).map fun x => (x, unlab (lbl w k x))))) =
        (.labels k.2 ((x :: xs).map fun x => (w (.inl (.inr x)), lbl w k x)), (k.1, k.1), before ((x :: xs).map (lbl w k))) := by
      simp only [List.map_cons, claimOf, val_map, val_mapM, val_input w hc, List.map_map, before, List.flatMap_cons, List.flatMap_map, Function.comp_def]
      rfl
    rw [this, if_pos ((rel_iff (.labels ..) (k.1, k.1)).2 ⟨o, rfl, List.forall_mem_map.2 fun _ _ => rfl⟩), fixed_map]; rfl
omit hc in
theorem prove_rotate (e' : s j' = some k') (f : Fine s) (n : j'.val = j + 1) (p p' l) {rows : Rows keys.Label}
    (r : ∀ y ∈ rows, ∃ x, y = (unlab (lbl w k x), unlab (lbl w k' x))) :
    fixed (tableOf w) (mid (byModel h D t c) (.prove (.rotate p p' rows) j j' l) s) =
      (fixed (tableOf w) ((Sys h D t c long).prove (.rotate k.2 k'.2 (rows.map (Prod.map lab lab))) (k.1, k'.1))).map (·, s) := by
  rw [mid, e, e', Option.elim_some, Option.elim_some, fixed_map, byModel, claimOf, pure_bind, proved, if_pos ((rel_iff (.rotation ..) (k.1, k'.1)).2
    ⟨(f j k e).1, (f j' k' e').1, ⟨j, (f j k e).2, n ▸ (f j' k' e').2⟩, List.forall_mem_map.2 fun y m => ?_⟩)]
  · simp only [List.nil_append, Option.map_id_fun', id_map, System.comap, sizeHom]
  · obtain ⟨x, rfl⟩ := r y m
    exact ⟨_, (lab_unlab _).symm, (lab_unlab _).symm⟩
end VrfRefine.Rotatable.Play
