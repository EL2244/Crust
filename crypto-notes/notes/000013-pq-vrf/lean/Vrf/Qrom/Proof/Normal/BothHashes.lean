import Vrf.Qrom.Statement.BothHashes
import Vrf.Qrom.Proof.Normal.Wrappers
import Vrf.Qrom.Proof.Normal.Ahead
/-! # Both hashes at once -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Code Tree)
open Common hiding right map_bind
section Kit
variable {I J Q G Z P α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}
theorem meets_inside {A : Attacker I Q R α} {c : Code I R α J RG β} {o w a u} (j) {q d h} (hA : A.Meets w (Law.Plain o · 1) q d h)
    (pw : Law.Pointwise o a 1 c.host) (h0 : ∀ i, Law.Calls u (c.first i) 0) (h1 : ∀ x s, Law.Calls u (c.host x s) (j * (w x).toNat))
    (h2 : ∀ y s, Law.Calls u (c.last y s) 0) : (A.inside c).Meets u (Law.Plain a · 1) q d (j * h) := by
  have key {t : Tree A.S Q R α} {q d h n} (v : t.Caps w (Law.Plain o · 1) q d h) (l : j * h ≤ n) (s) :
      (t.serve c.host c.last s).Caps u (Law.Plain a · 1) q d n := by
    induction t generalizing q d h n s with
    | ret y => exact Quantum.caps_after.2 (Law.spends_of_calls (h2 y s) (by omega) fun _ _ _ => trivial)
    | draw p f ih => exact fun b hb => ih b (v b hb) l s
    | ask x f ih =>
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le v.1
      rw [mul_add] at l
      refine Quantum.caps_after.2 (Law.spends_of_calls (h1 x s) (by omega) fun y _ _ => ih y.1 (v.2 y.1) ?_ y.2)
      rw [Nat.add_sub_cancel_left]; omega
    | act i op f ih => exact ⟨v.1, fun i => ih i (v.2 i) l s⟩
    | layer i f t ih => exact ⟨fun x => Quantum.plain_served pw (v.1 x) s, v.2.1, v.2.2.1, ih v.2.2.2 l s⟩
  exact ⟨hA.1, fun i => Quantum.caps_after.2 (Law.spends_of_calls (h0 i) (by omega) fun y _ _ => key (hA.2 y.1) (by omega) y.2)⟩
theorem same_inside {A : Attacker I Q R α} {c : Code I R α J RG β} {o w a k q d h} (u : A.Meets w (Law.Plain o · 1) q d h)
    (pw : Law.Pointwise o a k c.host) (j) : (c.run A.shadow j).Same ((A.inside c).shadow j) := by
  refine .of_alike ((congrArg (Alike _) (Quantum.shadow_after (c.first j) _ A.start)).mpr ?_)
  exact Alike.bind_right _ fun y => Quantum.shadow_serve c.last (u.2 y.1) (fun f v => Quantum.stays_plain pw v) _ _
theorem caps_less {S} {t : Tree S Q R α} {o ok q d h} (v : t.Caps all ok q d h) : t.Caps o ok q d h := by
  induction t generalizing q d h with
  | ret y => trivial
  | draw p f ih => exact fun b hb => ih b (v b hb)
  | ask x f ih =>
    exact ⟨(Bool.toNat_le _).trans v.1, fun r => (ih r (v.2 r)).mono (fun _ => id) le_rfl le_rfl (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
  | act i op f ih => exact ⟨v.1, fun i => ih i (v.2 i)⟩
  | layer i f t ih => exact ⟨v.1, v.2.1, v.2.2.1, ih v.2.2.2⟩
theorem delta_same {S : System Q R} (M : S.Sim) (E η) {p p' : S.Player Prop} (e : ∀ i, (p i).Same (p' i)) : M.delta E η p = M.delta E η p' := by
  unfold System.Sim.delta System.real
  have u : ((M.game η).run p ()).Same ((M.game η).run p' ()) :=
    (Prog.Same.serve (.right ((M.game η).first ()) fun y => .left ((e y.1).serve (M.game η).host y.2) _) _ _).map _
  rw [u.pr,
    Prog.Same.pr (p := S.bare.run p ()) (.right (S.bare.first ()) fun y => .left ((e y.1).serve S.bare.host y.2) _)]; rfl
/-- The exchange of two families of oracles. -/
def swap {U : P → Type} : (c : (Q ⊕ P) ⊕ Z) → Prog _ (Two (Two R V) U) (Two (Two R U) V c)
  | .inl (.inl x) => left (left (call x)) | .inl (.inr p) => right (call p) | .inr z => left (right (call z))
theorem swap_pr {U : P → Type} {E : Env Q R} (hE : Tabled E all) (ρ : (p : P) → PMF (U p)) (ν : (z : Z) → PMF (V z)) (p : Prog _ (Two (Two R U) V) Prop) :
    (beside (beside E (.random ρ)) (.random ν)).Pr p = (beside (beside E (.random ν)) (.random ρ)).Pr (p.via swap) := by
  rw [beside_pr, beside_pr, beside_pr, beside_pr]
  refine congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)
  refine nested_tables (e := Sum.swap) (fun | .inl _ => id | .inr _ => id) Sum.swap_leftInverse.injective ?_ fun t => ?_
  · rintro (a | a) <;> exact PMF.map_id _
  · refine (fixed_via _ _ _ ?_ p).symm
    rintro ((x | y) | z) <;> rfl
end Kit
theorem sinks : Sinks := fun Q Z X R V S _ _ n E ν fake hE => by
  intro E' S'
  refine ⟨fun η p => ?_, fun r D => ?_⟩
  · have lo := (lowers _ Z Prop _ V ((inner S X).system ((inner S X).lasting n)) (world E _ (unif S.In)) ν (tabled_beside hE _)).2 (left fake) η p
    rw [lo]; clear lo
    have run (k) : (sinking R V S.In (Values S X n).Reply _ Prop).run p k = (p k).via fun c => Prod.fst <$> (sinking R V S.In _ (Fin n → S.PK) Prop).host c () := by
      refine (congrArg (· >>= fun r : Prop × Unit => pure r.1) (serve_still _ (p k) ())).trans ((bind_map_left ..).trans ((bind_pure _).trans ?_))
      exact congrArg (Prog.via · (p k)) (funext fun | .inl (.inl (.inl _)) => rfl | .inl (.inl (.inr _)) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
    have ev (k e s) : ((besides ((inner S X).system ((inner S X).lasting n)) V).output k e s).via swap =
        ((inner S' X).system ((inner S' X).lasting n)).output k e s := by
      simp only [left, right, via_bind, via_via, via_call, swap, S']
    erw [funext run, System.Sim.delta, System.Sim.delta]
    congr 2
    · refine (swap_pr hE _ _ _).trans (congrArg _ ?_)
      simp only [Code.run, System.bare, via_bind, via_map, via_serve, via_pure]
      refine congrArg₂ _ (congrArg _ ?_) (funext fun y => congrArg (· >>= _) ?_)
      · simp only [left, via_map, via_each, via_via, via_call, swap, S']
      · erw [lowered, serve_via, serve_via]
        refine congrArg (Prog.serve · _ _) (funext fun c => funext fun s => ?_)
        rcases c with ((x | z) | e | a | p) | z
        exacts [rfl, rfl, (serve_call ..).trans ((via_map ..).trans ((congrArg _ (ev ..)).trans (by exact (bind_pure _).symm))), a.elim, p.elim, rfl]
    · refine (swap_pr hE _ _ _).trans (congrArg _ ?_)
      rw [game_run, game_run, Cipher.via_aside]
      refine congrArg₂ aside (funext fun | .inl e => e.elim | .inr _ => rfl) ?_
      refine (via_bind ..).trans (congrArg₂ Prog.bind ?_ (funext fun y => (via_bind ..).trans (congrArg (Prog.bind · _) ((via_serve ..).trans ?_))))
      · simp only [faked, System.Sim.under, left, right, via_map, via_via, via_call, swap]
        exact (via_map ..).trans (congrArg _ (via_via ..))
      · erw [lowered, serve_via, serve_via]
        refine congrArg (Prog.serve · _ _) (funext fun c => funext fun s => ?_)
        rcases c with ((x | z) | e | a | p) | z
        exacts [rfl, rfl, rfl, a.elim, p.elim, rfl]
  · simp only [weak, E', beside_pr, bind_aside]
    simp only [left, via_each, via_map, via_sample, S']
theorem sinksChecks : SinksChecks := fun Q Z X R V S _ _ n r E ν plain plain' corrupt asked any hE => by
  intro E' S' W W' P P'
  refine ⟨fun p => ?_, fun p => ?_⟩
  · have lo := (lowers _ Z _ _ V (probed W any) (world E _ (unif S.In)) ν (tabled_beside hE _)).1 (guesses W any) p
    rw [lo]; clear lo
    have run (k) : (sinking R V S.In (probed W any).Reply _ _).run p k =
        (p k).via fun c => Prod.fst <$> (sinking R V S.In _ (Fin n → S.PK) Unit).host c () := by
      refine (congrArg (· >>= fun r : _ × Unit => pure r.1) (serve_still _ (p k) ())).trans ((bind_map_left ..).trans ((bind_pure _).trans ?_))
      exact congrArg (Prog.via · (p k)) (funext fun | .inl (.inl (.inl _)) => rfl | .inl (.inl (.inr _)) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
    have ev (pk k x) : (left (R' := V) ((inner S X).eval pk k x)).via swap = (inner S' X).eval pk k x := by
      simp only [left, right, via_bind, via_via, via_call, swap, S']
    have pv (pk k x a) : (left (R' := V) ((inner S X).prove pk k x a)).via swap = (inner S' X).prove pk k x a := by
      simp only [left, right, via_bind, via_via, via_call, swap, S']
    have mp {β γ : Type} {f : β → γ} {u u'} (e : (left (R := Hash R (S.PK × X) S.In) (R' := V) u).via swap = u') :
        (left (f <$> u)).via swap = f <$> u' := by rw [← e, left, left, via_map, via_map]
    erw [funext run]
    refine (swap_pr hE _ _ _).trans (congrArg _ ((via_bind ..).trans (congrArg₂ Prog.bind ?_ (funext fun y => (via_bind ..).trans
      (congrArg₂ Prog.bind ((via_serve ..).trans ((serve_via ..).trans (.trans ?_ (serve_via ..).symm))) (funext ?_))))))
    · simp only [System.game, left, via_map, via_each, via_via, via_call, swap, S']
    · refine congrArg (Prog.serve · _ _) (funext fun c => funext fun s => ?_)
      rcases c with ((x | z) | c) | z
      any_goals rfl
      refine (serve_call ..).trans (.trans (?_ : _ = (probed W' any).host (.inr c) s) (bind_pure _).symm)
      rcases c with e | (_ | _) | (p | e) | g
      exacts [(via_map ..).trans (congrArg _ (ev ..)), (via_map ..).trans (congrArg _ (mp (mp (pv ..)))), rfl, p.elim,
        (via_map ..).trans (congrArg _ (mp (ev ..))), (via_map ..).trans (congrArg _ (mp (ev ..)))]
    · rintro ⟨_ | g, s⟩
      · rfl
      have : System.acts (S := probed W any) s.2.2 = System.acts (S := probed W' any) s.2.2 :=
        congrArg (List.filterMap · s.2.2) (funext (by rintro ⟨_ | (_ | _) | _, _⟩ <;> rfl))
      exact (mp (ev ..)).trans (congrArg (fun l => (fun y => (¬ System.Opened (S := probed W any) l g.1 ∧ _) ∧ y = some g.2) <$> _) this)
  · have lo := (lowers _ Z _ _ V (probed P any) E ν hE).1 (guesses P any) p
    rw [lo]; clear lo
    have ev (pk k x) : left (R' := V) ((pooled S r).eval pk k x) = (pooled S' r).eval pk k x := by
      simp only [left, via_ite, via_pure, S']
    have pv (pk k x a) : left (R' := V) ((pooled S r).prove pk k x a) = (pooled S' r).prove pk k x a := by
      simp only [left, via_ite, via_pure, via_map, S']
    have mp {β γ : Type} {f : β → γ} {u u'} (e : left (R := R) (R' := V) u = u') : left (f <$> u) = f <$> u' := by rw [← e, left, left, via_map]
    unfold System.chance Code.run
    refine congrArg E'.Pr (congrArg₂ Prog.bind ?_ (funext fun y => congrArg₂ Prog.bind (congrArg (Prog.serve · (lowered (p y.1)) y.2) ?_) (funext ?_)))
    · simp only [System.game, left, via_map, via_each, via_bind, via_sample, via_pure, S']
    · funext c s
      rcases c with x | e | (_ | _) | (p | e) | g
      exacts [rfl, congrArg (_ <$> ·) (ev ..), congrArg (_ <$> ·) (mp (mp (pv ..))), rfl, p.elim, congrArg (_ <$> ·) (mp (ev ..)),
        congrArg (_ <$> ·) (mp (ev ..))]
    · rintro ⟨_ | g, s⟩
      · rfl
      have : System.acts (S := probed P any) s.2.2 = System.acts (S := probed P' any) s.2.2 :=
        congrArg (List.filterMap · s.2.2) (funext (by rintro ⟨_ | (_ | _) | _, _⟩ <;> rfl))
      exact (mp (ev ..)).trans (congrArg (fun l => (fun y => (¬ System.Opened (S := probed P any) l g.1 ∧ _) ∧ y = some g.2) <$> _) this)
theorem weakOutside : WeakOutside := fun Q X R S _ _ _ _ _ n r E fake B => by
  intro T A q d h hE nd hA l t D
  have pw : Law.Pointwise all all 1 (outputting T B Prop).host := by
    rintro (x | e | a | p) s u <;> first | exact a.elim | exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  have m := meets_inside (u := reading) 1 hA pw (fun _ => trivial) (by
    rintro ((x | z) | e | a | p) s <;> first | exact a.elim | exact ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial
  rw [one_mul] at m
  refine le_trans (le_of_eq ?_) (weak_holds Q X R S n r E fake _ q d h hE nd m l).1
  refine ((outside _ _ T B _ _).1 _ _ (tabled_beside hE _)).trans (delta_same _ _ _ fun k => ?_)
  rw [← (outsideLifts _ _ _ T B).1]
  exact same_inside hA pw k
theorem bothHashes : BothHashes := fun Q X Y R S _ _ _ _ _ n r E μ fake A q d h hE nd hA l => by
  intro t M L B D
  have pw : Law.Pointwise Sum.isLeft all 1 L.host := by
    rintro ((x | z) | e) s u <;> first | exact (Bool.false_ne_true u).elim | exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  let c := sinking (P := S.PK × X) R L.V S.In (Values S X n).Reply (Fin n → S.PK) Prop
  have pw' : Law.Pointwise all all 1 c.host := by
    rintro (((x | z) | e) | z) s u <;> exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  have m₁ : (A.through L).Meets (Sum.elim reading fun _ => false) (Law.Plain all · 1) q d (1 * h) :=
    meets_inside 1 hA pw (fun _ => trivial) (by
      rintro (((x | z) | z) | e | a | p) s
      exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩,
        ⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩, a.elim, p.elim]) fun _ _ => trivial
  have m₂ : B.Meets reading (Law.Plain all · 1) q d (1 * (1 * h)) := meets_inside 1 m₁ pw' (fun _ => trivial) (by
    rintro (((x | z) | e) | z) s <;> exact ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial
  rw [one_mul, one_mul] at m₂
  have nd' (pk k u) : NoDraw ((below S L.V).eval pk k u) := Hop.noDraw_via (nd pk k u) fun _ _ => trivial
  obtain ⟨w, cost⟩ := weak_holds _ X _ (below S L.V) n r (beside E (.random L.ν)) (left fake) B q d h (tabled_beside hE _) nd' m₂ l
  refine ⟨?_, cost⟩
  obtain ⟨s₁, s₂⟩ := sinks Q _ X R L.V S n E L.ν fake hE
  have mk : (hashed (Values S X n) Y id named).mark = Sum.isLeft := funext fun | .inl _ | .inr (.output _) => rfl
  have a := (pseudorandom _ _ Y _ _ (Values S X n) id named μ M (fun _ => unif S.Out) 1 (outside _ _ _ ∅ _ _).2.2).2 (world E _ (unif S.In)) _
    A.shadow 1 q d h (tabled_beside hE _) (by positivity) (fun _ => Witness.spread) fun i => mk ▸
      (counting.1 _ _ _ _ A _ 1 q d h ⟨hA.1, fun i => caps_less (hA.2 i)⟩).1 i _ _ (fun _ => id) (by rintro ((_ | _) | _) u <;> first | rfl | cases u)
  have e : M.delta (world E _ (unif S.In)) (fun _ => unif S.Out) (L.run A.shadow) = _ :=
    (delta_same M _ _ fun k => ((same_inside (c := ⟨L.σ, L.first, L.host, L.last⟩) hA pw k).serve (keeps L.ν) _).map Prod.fst).trans
      ((s₁ _ _).trans (delta_same _ _ _ fun k => same_inside m₁ pw' k))
  have k₁ : (beside E (.random L.ν)).Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each n fun _ => (below S L.V).keygen) =
      E.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each n fun _ => S.keygen) := by
    rw [beside_pr, ← aside_only L.ν (_ <$> each n fun _ => S.keygen), left, via_map, via_each]
  have k₂ : (beside E (.random L.ν)).Pr ((¬ Injective ·) <$> left fake) = E.Pr ((¬ Injective ·) <$> fake) := by
    rw [beside_pr, aside_map, aside_only]
  rw [s₂, k₁, k₂, ← e] at w
  rw [Nat.cast_one, one_mul, mul_one_div] at a
  linarith
end Vrf.Qrom.Normal
