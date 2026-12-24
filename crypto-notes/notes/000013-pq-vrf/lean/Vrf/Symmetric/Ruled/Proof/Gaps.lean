import Vrf.Symmetric.Ruled.Proof.Found
import Vrf.Symmetric.AnyKey.Proof.Correct
import Vrf.Symmetric.Quantum.Proof.Lift
import Vrf.Symmetric.Statement.AsconRuled
/-! # A gap in a frame is a rare event at the cell that the prover names -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom Fintype Effort
open Common hiding beside right
open Quantum (Tabled Code)
open Nizk (World own)
variable {G Z H W P K SK Y : Type} {RG : G → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
section Counts
variable {J α : Type} {RJ : J → Type} {m : Z → Bool} {n : ℕ}
abbrev low (m : Z → Bool) : G ⊕ Z → Bool := Sum.elim (fun _ => false) m
theorem calls_fill {γ η} {p : World RG V α} (h : Law.Calls (low m) p n) : Law.Calls m ((left (R' := RJ) p).via (fill γ η)) n := by
  rw [left, via_via]
  exact Nizk.calls_via_one (fun | .inl _ => by rw [via_call]; trivial | .inr _ => by rw [via_call]; exact Hop.calls_call _ le_rfl) h
theorem low_left (p : Prog G RG α) : Law.Calls (low m) (left (R' := V) p) 0 := Nizk.calls_via_zero (fun _ => by exact Hop.calls_call _ le_rfl) p
theorem low_own {p : Prog Z V α} (h : Law.Calls m p n) : Law.Calls (low m) (own (RG := RG) p) n :=
  Nizk.calls_via_one (fun _ => by exact Hop.calls_call _ le_rfl) h
theorem low_free {p : World RG V α} (h : Law.Calls Sum.isRight p 0) : Law.Calls (low m) p 0 :=
  via_self p ▸ Nizk.calls_via_one (fun | .inl _ => Hop.calls_call _ le_rfl | .inr _ => Hop.calls_one _) h
end Counts
namespace Frame
variable (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (gen : World RG V (F.PK × SK)) (key : SK → F.Key)
  (prove : SK → F.St → W → Prog Z V (Option P))
theorem owned_fails (hv : ∀ s π, NoDraw (Γ.verify s π)) (strict : Bool) (g pk k x) :
    let y := val (fun c => g (.inl c)) (F.ownerSt pk (key k) x); let t := fun z => g (.inl (.inr z))
    mean (fixed g (((F.owned Γ SK gen key prove).hashed Y).fails strict pk (k, k) x ())) ind ≤
      mean (fixed t (prove k y.1 y.2)) fun π => ind (π.elim (strict = true) fun π => val t (Γ.verify y.1 π) = false) := by
  simp only [Scheme.fails, Math.fixed_seq, Normal.fixed_outer, Math.fixed_left, Math.fixed_map, fixed_eq_val _ (F.noDraw_value ..),
    fixed_eq_val _ (F.noDraw_stmt ..), fixed_eq_val _ (noDraw_left (F.plain.2.2.2 ..)), PMF.pure_map, PMF.pure_bind, mean_bind,
    mean_pure, Math.fixed_pure, own, ← Core.right.eq_1, Math.fixed_right, ownerSt, val_bind]
  refine mean_mono _ fun π _ => ?_
  cases π with
  | none => simp
  | some π =>
    simp only [Option.map_some, Option.elim_some, Math.fixed_seq, Normal.fixed_outer, Math.fixed_map, fixed_eq_val _ (F.noDraw_stmt ..),
      PMF.pure_map, PMF.pure_bind, mean_pure, Math.fixed_pure, Math.fixed_right, fixed_eq_val _ (hv ..)]
    refine ind_mono fun h => Bool.eq_false_iff.2 fun e => ?_
    erw [if_pos e] at h
    simp at h
/-- The key's code does not call Z. On valid statements a proof passes, and none comes only if the test fails at the cell that aim names. -/
structure Aims (valid : F.St × W → Prop) (o : Z → Bool) (aim : SK → F.St → W → Prog Z V H) (bad : H → Prog Z V Prop) (w : ℕ) : Prop where
  (plain : ∀ s π, NoDraw (Γ.verify s π)) (gen₀ : Law.Calls Sum.isRight gen 0) (read₀ : ∀ pk, Law.Calls Sum.isRight (F.read pk) 0)
  honest : ∀ g, ∀ y ∈ (fixed g gen).support, ∀ x, valid (val g (F.ownerSt y.1 (key y.2) x))
  passes : ∀ t k y π, valid y → some π ∈ (fixed t (prove k y.1 y.2)).support → val t (Γ.verify y.1 π) = true
  stuck : ∀ t k (y : F.St × W), mean (fixed t (prove k y.1 y.2)) (fun π => ind (π = none)) ≤ mean (fixed t (aim k y.1 y.2 >>= bad)) ind
  (quiet : ∀ k s y, Law.Calls o (aim k s y) 0) (calls : ∀ k s y, Law.Calls o (prove k s y) w)
variable {F Γ gen key prove} {valid o} {aim : SK → F.St → W → Prog Z V H} {bad w} (a : F.Aims Γ gen key prove valid o aim bad w)
  {E : Env G RG} (hE : Tabled E all) (μ : PMF Y)
theorem stateless : ((F.owned Γ SK gen key prove).hashed Y).Stateless := fun _ _ _ _ => Nizk.leaves_via (Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
  Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => by exact rfl) _
include a hE in
theorem Aims.errs (U A) : (((F.owned Γ SK gen key prove).hashed Y).system U).chance
    (beside (beside E (.random ν)) (.random fun _ => μ)) (Scheme.errs U) A = 0 := by
  refine le_antisymm ((chance_keys _ stateless U _ A (fun b pk k _ => Scheme.fails _ false pk k b.2.1 b.2.2) Prod.fst).le.trans
    (Normal.pr_le_const (Normal.tabled_beside (Normal.tabled_beside hE _) _) le_rfl fun g => ?_)) (Env.pr_nonneg ..)
  simp only [Math.fixed_seq, ← mean_ind_true, mean_bind]
  refine ENNReal.toReal_le_of_le_ofReal le_rfl (ENNReal.ofReal_zero ▸ mean_le _ fun k hk => mean_le _ fun r _ =>
    (F.owned_fails Γ gen key prove a.plain ..).trans (mean_le _ fun π hπ => (ind_neg ?_).le))
  cases π with
  | none => simp
  | some π => simp [a.passes _ _ _ π (a.honest _ _ (Math.fixed_left g gen ▸ mem_each g hk _) _) hπ]
/-- The attacker among owners with the keys k, and the cell of the input that it names. -/
def aimed (aim : SK → F.St → W → Prog Z V H) (U : ((F.owned Γ SK gen key prove).hashed Y).Users)
    (A : (((F.owned Γ SK gen key prove).hashed Y).system U).Player (Fin U.n × F.In × Unit)) (k : Fin U.n → F.PK × SK) :
    Prog _ (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) H :=
  (A fun j => (k j).1).serve (((F.owned Γ SK gen key prove).hashed Y).system U).host (fun j => (k j).1, fun j => ((k j).2, (k j).2), []) >>= fun r =>
    left (F.ownerSt (k r.1.1).1 (key (k r.1.1).2) r.1.2.1 >>= fun y => own (aim (k r.1.1).2 y.1 y.2))
include a hE in
theorem Aims.gaps (U due A) {c : ℝ} (h : ∀ γ η k, (Env.random ν).Pr ((aimed aim U A k).via (fill γ η) >>= bad) ≤ c) :
    (((F.owned Γ SK gen key prove).hashed Y).system U).chance (beside (beside E (.random ν)) (.random fun _ => μ)) (Scheme.gaps U due) A ≤ c := by
  refine (chance_keys _ stateless U _ A (fun b pk k l => (due l (b.1, b.2.1) ∧ ·) <$> Scheme.fails _ true pk k b.2.1 b.2.2) Prod.fst).le.trans ?_
  refine (Normal.pr_mono (Normal.tabled_beside (Normal.tabled_beside hE _) _) (p' := each U.n (fun _ => left gen) >>= fun k =>
    aimed aim U A k >>= fun h => left (own (bad h))) fun g => ?_).trans (fill_le hE _ fun γ η => ?_)
  · simp only [aimed, Math.fixed_seq, ← mean_ind_true, mean_bind, Math.fixed_map, mean_map, Math.fixed_left, fixed_eq_val _ (F.noDraw_owned ..),
      mean_pure, own, ← Core.right.eq_1, Math.fixed_right]
    refine mean_mono _ fun k hk => mean_mono _ fun r _ => (mean_mono _ fun _ _ => ind_mono And.right).trans
      ((F.owned_fails Γ gen key prove a.plain ..).trans (.trans (mean_mono _ (g' := fun π => ind (π = none)) fun π hπ => ind_mono ?_) ((a.stuck ..).trans_eq ?_)))
    · cases π with
      | none => simp
      | some π => simp [a.passes _ _ _ π (a.honest _ _ (Math.fixed_left g gen ▸ mem_each g hk _) _) hπ]
    · rw [Math.fixed_seq, mean_bind]
  · rw [via_bind]
    refine pr_free ?_ fun k => le_of_eq_of_le ?_ (h γ η k)
    · rw [via_each]; exact Hop.calls_each (n := 0) fun _ => calls_fill (low_free a.gen₀)
    · simp only [via_bind, left, own, via_via, via_call, fill, via_self]
include a in
theorem Aims.counted [Nonempty H] [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] [Nonempty Y] (U A) {e : Effort} {n}
    (u : ∀ k, e.Fits Sum.isLeft (A k)) (hn : Sends Sum.isLeft A n) (γ η k) :
    Counted all o 1 e.q e.d (e.h + n * w) ((aimed (Γ := Γ) (gen := gen) (key := key) (prove := prove) (Y := Y) aim U A k).via (fill γ η)) := by
  let S := ((F.owned Γ SK gen key prove).hashed Y).system U
  have st (pk x y) : Law.Calls (low o) (F.stmt pk x y) 0 := lawCalls_bind (a := 0) (b := 0) (low_free (a.read₀ pk)) fun _ =>
    lawCalls_bind (a := 0) (b := 0) (low_left _) fun _ => lawCalls_bind (a := 0) (b := 0) (low_left _) fun _ => trivial
  let c : Code S.Pub (Two _ S.Reply) (Fin U.n × F.In × Unit) Unit V H :=
    ⟨S.State, fun _ => pure (fun j => (k j).1, fun j => (k j).1, fun j => ((k j).2, (k j).2), []), fun x s => (S.host x s).via (fill γ η),
      fun r _ => (left (F.ownerSt (k r.1).1 (key (k r.1).2) r.2.1 >>= fun y => own (aim (k r.1).2 y.1 y.2))).via (fill γ η)⟩
  have : ∀ x, Nonempty (Two (Two (Two RG V) fun _ : (F.PK × F.In) × F.Val => Y) S.Reply x) := fun
    | .inl (.inl (.inl _)) | .inl (.inl (.inr _)) | .inl (.inr _) => inferInstance | .inr (.output _) => ⟨none⟩
    | .inr (.act (.prove ..)) => ⟨none, ()⟩ | .inr (.act (.corrupt _)) => ⟨none⟩ | .inr (.peek p) => p.elim
  have := Lifting.counted (c := c) (a' := all) (o' := o) (i := fun _ j => (k j).1) (r := 0) (w := w) ⟨?_, fun _ => ⟨trivial, rfl⟩, ?_, fun r _ => ?_⟩
    (fun k => (has_of_fits (u k)).counted) hn ()
  · rw [zero_add, add_comm, mul_comm] at this
    refine this.same (.of_eq ?_)
    simp only [aimed, via_bind, via_serve, Code.run, c, pure_bind, S]
  · rintro (x | x) s hx
    · refine ⟨fill γ η x, ?_, (via_map ..).trans (congrArg _ (via_call ..))⟩
      rcases x with (x | x) | x
      exacts [trivial, ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, trivial]
    · cases hx
  · rintro (x | e | (⟨i, x, _⟩ | i) | p) s hx
    · cases hx rfl
    · simp only [c, S, System.host, via_map, outer, via_bind]
      refine lawCalls_map _ (lawCalls_mono (a := 0) ?_ (Nat.zero_le _))
      refine lawCalls_bind (a := 0) (b := 0) (calls_fill (lawCalls_map _ (low_left _))) ?_
      rintro (_ | y) <;> trivial
    · simp only [c, S, System.host, via_map]
      refine lawCalls_map _ (lawCalls_map _ (calls_fill ?_))
      exact Hop.calls_le (low_left _) (fun _ => Hop.calls_le (st ..) (fun _ => Hop.calls_le (low_left _) (fun _ =>
        Hop.calls_add (m := 0) (low_own (a.calls ..)) fun _ => trivial) (zero_add w).le) (zero_add w).le) (zero_add w).le
    · trivial
    · exact p.elim
  · exact calls_fill (lawCalls_bind (a := 0) (b := 0) (lawCalls_bind (a := 0) (b := 0) (low_left _) fun _ => lawCalls_bind (a := 0) (b := 0) (st ..) fun _ =>
      lawCalls_bind (a := 0) (b := 0) (low_left _) fun _ => trivial) fun _ => low_own (a.quiet ..))
include a hE in
theorem Aims.served [Nonempty H] [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] [∀ z, Fintype (V z)] {own' ε} (r : Rare ν own' bad ε)
    (ho : o = fun z => (own' z).isSome) :
    Served ((F.owned Γ SK gen key prove).hashed Y) (beside (beside E (.random ν)) (.random fun _ => μ)) fun e n => e.work (n * w + 1) * ε := by
  have : Nonempty Y := ⟨μ.support_nonempty.some⟩
  refine ⟨a.errs hE μ, fun U due A e n u hn => a.gaps hE μ U due A fun γ η k => (r.found (ho ▸ a.counted U A u hn γ η k)).trans_eq ?_⟩
  rw [work_eq]; push_cast; rw [add_assoc]
include a hE in
theorem Aims.correct [Fintype H] {own' ε} (r : Rare ν own' bad ε) :
    Correct ((F.owned Γ SK gen key prove).hashed Y) (beside (beside E (.random ν)) (.random fun _ => μ)) (card H * ε) :=
  ⟨a.errs hE μ, fun U due A => a.gaps hE μ U due A fun _ _ _ => r.all _⟩
end Frame
end Vrf.Symmetric
