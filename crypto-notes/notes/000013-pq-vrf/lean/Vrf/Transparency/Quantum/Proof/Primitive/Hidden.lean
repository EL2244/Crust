import Vrf.Transparency.Quantum.Proof.Primitive.Server
/-! # Theorem 4 for an ideal permutation -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Function Anchored
variable {X K S F Sh C Sd Z P α β : Type} [Field F] [Fintype F] [AddCommGroup Sh] [AddCommGroup K] [Fintype K] [Fintype S] [Nonempty S]
  {V : Z → Type} {N : ℕ} (inn out : K →+ F) (key : F → K) (short : F →+ Sh)
local notation "V'" => Two (fun _ : Bool × F => F) V
theorem reads_via {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {a o a' o'} {h : (x : Q) → Prog Q' A' (A x)}
    (hh : ∀ x, a x → Reads a' o' (h x) (o x).toNat) {p : Prog Q A α} : ∀ {n}, Reads a o p n → Reads a' o' (p.via h) n := by
  induction p with
  | ret => intros; trivial
  | draw => exact fun h => h.elim
  | ask x k ih => exact fun r => Nat.add_sub_cancel' r.2.1 ▸ reads_bind (hh x r.1) fun y => ih y (r.2.2 y)
/-- Both forms of key use, by calls to the permutation. -/
def anchoredCalls : Calling (fun _ : Bool × F => F)
    (fun π => Anchored.labelling (S := S) (C := C) (P := P) (Sd := Sd) (Ideal.keyed inn out π)) both 1 where
  keygen j := .draw (unif K) fun k => .draw (unif S) fun s => .ask (.inr (.inl (.inl (false, s)))) fun h : F => .ask (.inl (true, h + inn k)) fun y =>
    .ask (.inr (.inl (.inr ((false, s), y + out k)))) fun a : Fˣ × F => .ret (k, ⟨false, s, y + out k, h, a.1, a.2⟩)
  label k p u := .ask (.inl (true, u.elim (fun u => p.α * u + p.β) id + inn k)) fun y => .ret (y + out k)
  keygen_eq _ _ := rfl
  label_eq _ _ _ u := by cases u <;> rfl
  same _ _ := ⟨rfl, rfl⟩
  keygen_calls _ := by simp [Law.Calls]
  label_calls k p u := by simp [Law.Calls]
def sealBy (j : Fin N) (late : Bool) (p : Pk S F) (y : F) : Below X K S F Sh C P Sd V' N (K × (Fin 5 → F) × (Fin 4 → F)) :=
  points p y >>= fun h => firstPoint p y >>= fun h₀ => call (Transparency.Back.label j late (Arg.entry p y)) >>= fun z : F =>
    (fun v : Fin 4 → F => (key z, Fin.cons h₀ h, fun i => v i + out (key z))) <$>
      each 4 fun i => call (Transparency.Back.pass (Sum.inr (Sum.inl (true, h i + inn (key z)))))
def sealedBy (M : Server X K S F Sh C P Sd V' N α) : Below X K S F Sh C P Sd V' N α :=
  M.via fun | .inl q => call q | .inr (j, late, _, p, y) => sealBy inn out key j late p y
theorem fix_seal (π : Equiv.Perm F) (j late) (p : Pk S F) (y) : fixFront (both π) (sealBy (X := X) (Sh := Sh) (C := C) (P := P) (Sd := Sd) (V := V) (N := N)
    inn out key j late p y) = points p y >>= sealAt (Ideal.cipher inn out key short π) j late p y := by
  have e {Q γ} {A : Q → Type} : ∀ (n : ℕ) (f : Fin n → γ), (each n fun i => (pure (f i) : Prog Q A γ)) = pure f := by
    intro n; induction n with
    | zero => exact fun f => congrArg pure (Subsingleton.elim ..)
    | succ n ih => intro f; simp only [each_succ, pure_bind, ih]; exact congrArg pure (Fin.cons_self_tail f)
  simp only [sealBy, fixFront, points, firstPoint, sealAt, via_bind, via_map, via_call, via_each]
  congr 1; funext h; congr 1; funext h₀; congr 1; funext z; erw [e]; rfl
theorem fix_sealed (π : Equiv.Perm F) (M : Server X K S F Sh C P Sd V' N α) :
    fixFront (both π) (sealedBy inn out key M) = sealed (Ideal.cipher inn out key short π) (M.via (downMid (both π))) := by
  simp only [fixFront, sealedBy, sealed, via_via]; congr 1; funext x
  rcases x with ((x | x | z) | _ | _ | _ | _) | ⟨j, l, _, p, y⟩
  all_goals first | exact fix_seal inn out key short π j l p y | rfl
theorem cost_seal {o wp wl wq} (j : Fin N) (late) (p : Pk S F) (y) : Costs (backW o wp wl wq) (sealBy (X := X) (Sh := Sh) (C := C) (P := P) (Sd := Sd) (V := V)
    inn out key j late p y) (o .points + (o .args + (wl + 4 * o .proofs))) :=
  (Costs.call le_rfl).bind fun _ => Costs.bind (.map _ (.call le_rfl)) fun _ => (Costs.call le_rfl).bind fun _ => .map _ (.each _ fun _ => .call le_rfl)
variable (T : Tester (Anchored.Says S F Sh) (K × K) P V) (keep : Bool)
local notation "Out" => Prog ((Bool × F) ⊕ All X S F C P Sd Z ⊕ Pk S F × F)
  (Two (fun _ => F) (Two (All.Ans X S F C P Sd V) fun _ => Option (Fin 4 → F)))
def idleBy : (x : (Bool × F) ⊕ Tell (All X S F C P Sd Z) (Arg X S F Sd) ⊕ K) →
    Out (Two (fun _ => F) (Two (Tell.Reply (All.Ans X S F C P Sd V) F (Pub S F)) fun _ => Bool) x)
  | .inl c => call (Sum.inl c) | .inr (.inl (.pass x)) => call (Sum.inr (Sum.inl x))
  | .inr (.inl .pub) => Core.right (left (left (left ((Anchored.labelling (Ideal.keyed inn out 1)).fake 0))))
  | .inr (.inl (.label _)) => pure 0 | .inr (.inr _) => pure false
def lowBy (q : BQ X S F Sh C P Sd (Bool × F ⊕ Z) N) (s : Base (Arg X S F Sd) F K (Pub S F) N T) :
    Out (q.Reply (All.Ans X S F C P Sd V') F K (Pub S F) P × Base (Arg X S F Sd) F K (Pub S F) N T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((storing keep q s.1).serve ((anchoredCalls inn out).back 1 T false N) s.2).via (idleBy inn out)
def hostBy : (x : Mid X S F Sh C P Sd (Bool × F ⊕ Z) N) → Base (Arg X S F Sd) F K (Pub S F) N T × List (Pk S F × F) →
    Out (Mid.Ans X K S F Sh C P Sd V' N x × Base (Arg X S F Sd) F K (Pub S F) N T × List (Pk S F × F))
  | .inl q, s => (fun r => (r.1, r.2, s.2)) <$> lowBy inn out T keep q s.1
  | .inr (j, late, hid, p, y), s => if late ∧ hid ∧ (p, y) ∉ s.2 then do
      let r ← (do pure (← points p y, ← firstPoint p y) : Below X K S F Sh C P Sd V' N _).serve (lowBy inn out T keep) s.1
      let v : Option (Fin 4 → F) ← call (Sum.inr (Sum.inr (p, y)))
      pure ((key 0, Fin.cons r.1.2 r.1.1, v.getD 0), r.2, (p, y) :: s.2)
    else (fun r => (r.1, r.2, (p, y) :: s.2)) <$> (sealBy inn out key j late p y).serve (lowBy inn out T keep) s.1
/-- The distinguisher on entry keys, with calls to the permutation. -/
def sealerBy (M : Server X K S F Sh C P Sd V' N Prop) : Out Prop := Prod.fst <$> M.serve (hostBy inn out key T keep) (Base.first T, [])
variable [Inhabited C] [Fintype Sd] [Nonempty Sd] [∀ z, Nonempty (V z)]
theorem fix_low (π : Equiv.Perm F) (q : BQ X S F Sh C P Sd (Bool × F ⊕ Z) N) (s) : fix (both π) (lowBy inn out T keep q s) =
    left ((fixFront (both π) (call q)).serve (base (Anchored.labelling (Ideal.cipher inn out key short π).E) T keep) s) := by
  have idle {γ} (p : Calls (fun _ : Bool × F => F) (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) F K (Pub S F) V γ) :
      fix (both π) (p.via (idleBy inn out)) = left ((fix (both π) p).via (R' := All.Ans X S F C P Sd V) fun
        | .inl (.pass x) => call x | .inl .pub => left (left ((Anchored.labelling (Ideal.keyed inn out π)).fake 0))
        | .inl (.label _) => pure 0 | .inr _ => pure false) := by
    simp only [fix, left, via_via]; congr 1; funext x; rcases x with _ | (_ | _ | _) | _ <;> rfl
  rw [← settled_eq, lowBy, fix_map, idle, fix_serve]
  simp only [(anchoredCalls inn out).fix_back]
  rcases q with ((x | x | z) | _ | _ | _ | ⟨σ, j, j', l⟩)
  case prove =>
    simp only [fixFront, via_call, serve_call, settled, storing, left_map]
    cases s.1.find? _; swap; rfl
    simp only [Option.elim, serve_map, serve_call]; congr 3
  case inr.inl => rfl
  all_goals
    simp only [fixFront, via_call, serve_call, settled, storing, left_map, serve_map]
    congr 3
theorem fix_below (π : Equiv.Perm F) (p : Below X K S F Sh C P Sd V' N α) (s) : fix (both π) (p.serve (lowBy inn out T keep) s) =
    left ((fixFront (both π) p).serve (base (Anchored.labelling (Ideal.cipher inn out key short π).E) T keep) s) := by
  rw [fix_serve, fixFront, serve_via, left, via_serve]
  simp only [fix_low inn out key short, fixFront, via_call, left]
theorem fix_sealer (π : Equiv.Perm F) (M : Server X K S F Sh C P Sd V' N Prop) :
    fix (both π) (sealerBy inn out key T keep M) = sealer (Ideal.cipher inn out key short π) T keep (M.via (downMid (both π))) := by
  rw [sealer_eq, sealerBy, fix_map, fix_serve, serve_via]
  congr 2; funext x s
  rcases x with q | ⟨j, late, hid, p, y⟩
  · rw [hostBy, fix_map, fix_low inn out key short]
    rcases q with ((x | x | z) | _ | _ | _ | _) <;> simp only [downMid, back', serve_call, sealHost, fixFront, via_call]; rfl
  · simp only [hostBy, downMid, serve_call, sealHost]; split
    · simp only [fix_bind, fix_below inn out key short]; rfl
    · rw [fix_map, fix_below inn out key short, fix_seal inn out key short]
/-- Marks: `u` on the permutation, `v` on the points, `r` on requests. -/
def markBy (u v r : Bool) : (Bool × F) ⊕ All X S F C P Sd Z ⊕ Pk S F × F → Bool :=
  Sum.elim (fun _ => u) (Sum.elim (fun x => v && Anchored.family x = .points) fun _ => r)
def weigh (u v : Bool) : Anchored.Family → ℕ | .proofs => u.toNat | .points => v.toNat | _ => 0
theorem low_passes (u v r : Bool) (x s) : ∃ f, Reads (Sum.elim all Sum.isLeft) (markBy u v r) f (weigh u v (Anchored.family x)) ∧
    lowBy (X := X) (C := C) (Sd := Sd) (N := N) inn out T keep (.pass x) s = (·, s) <$> f := by
  obtain ⟨f, h, e⟩ := (anchoredCalls (C := C) (P := P) (Sd := Sd) inn out).passes (N := N) (X := Arg X S F Sd) 1 T false N (o := fun x : All X S F C P Sd (Bool × F ⊕ Z) => weigh u v (Anchored.family x) = 1)
    (μ := toMark (fun c => weigh u v (Anchored.family c) = 1) false) u (fun c e => by simp [weigh, Anchored.family, e])
    (.inl ⟨fun c => by rcases c with ((_ | _ | _) | _) | _ <;> rfl, fun _ => rfl⟩) (.pass x) s.2 rfl
  refine ⟨f.via (idleBy inn out), ?_, by simp only [lowBy, storing, serve_map, serve_call, e, via_map, Functor.map_map]⟩
  have : (if onMark (X := Arg X S F Sd) (S := Anchored.Says S F Sh) (N := N) (fun x : All X S F C P Sd (Bool × F ⊕ Z) => decide (weigh u v (Anchored.family x) = 1))
      (.pass x) then 1 else 0) = weigh u v (Anchored.family x) := by cases u <;> cases v <;> cases e : Anchored.family x <;> simp [onMark, weigh, e]
  refine this ▸ reads_via (fun y hy => ?_) h
  rcases y with _ | (y | _ | _) | _ <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | trivial | skip
  exact ⟨rfl, by cases v <;> cases e : Anchored.family y <;> simp [markBy, toMark, weigh, e], fun _ => trivial⟩
theorem cost_low (u v r : Bool) (q s) : Costs (fun x => (markBy u v r x).toNat) (lowBy (X := X) (C := C) (Sd := Sd) (N := N) inn out T keep q s)
    (backW (weigh u v) u.toNat (2 * u.toNat) 0 q) := by
  let w x := (markBy (X := X) (S := S) (C := C) (P := P) (Sd := Sd) (Z := Z) (F := F) u v r x).toNat
  have real (j : ℕ) (o : Option (K × Pub S F)) : Costs w ((o.elim (raise ((anchoredCalls inn out).keygen j)) pure).via (idleBy (V := V) inn out)) u.toNat := by
    cases o; swap; trivial
    exact fun _ _ _ _ => ⟨by simp [w, markBy, Anchored.family], fun _ => ⟨by simp [w, markBy, Anchored.family], fun _ => ⟨by simp [w, markBy, Anchored.family], fun _ => trivial⟩⟩⟩
  have fake (j : ℕ) (o : Option (Pub S F)) : Costs w ((Core.right (((Anchored.labelling (Ideal.keyed inn out 1)).keyless j o).via fun g =>
      call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g)))))).via (idleBy (V := V) inn out)) 0 := by
    cases o; swap; trivial
    exact fun _ _ => ⟨by simp [w, markBy, Anchored.family], fun _ _ _ => ⟨by simp [w, markBy, Anchored.family], fun _ => trivial⟩⟩
  obtain ⟨l₀, s, z⟩ := s
  rcases q with (x | ⟨j, _ | _⟩ | ⟨j, _ | _, x⟩ | j | ⟨σ, j, j', l⟩)
  · obtain ⟨f, h, e⟩ := low_passes (N := N) inn out T keep u v r x (l₀, s, z)
    exact e ▸ .map _ (Costs.iff.2 (calls_of_reads h))
  all_goals simp only [lowBy, storing, serve_map, serve_call, Calling.back, source_last, backW, Post.back]
  · simp only [Bool.false_eq_true, if_false, if_true, via_map]; exact .map _ (.map _ (.map _ (real ..)))
  · simp only [if_true, reduceCtorEq, if_false, Core.right, via_map]; exact .map _ (.map _ (.map _ ((fake ..).le (Nat.zero_le _))))
  · simp only [Bool.false_eq_true, if_false, if_true, via_map, via_bind]
    refine .map _ (.map _ (((real ..).bind (m := u.toNat) fun _ => ?_).le (by omega)))
    exact ⟨by simp [w, markBy, Anchored.family], fun _ => ⟨by simp [w, markBy, Anchored.family], fun _ => trivial⟩⟩
  · simp only [if_true, reduceCtorEq, if_false, Core.right, via_map, via_bind]
    refine .map _ (.map _ (((fake ..).bind (m := 0) fun _ => .map _ ?_).le (Nat.zero_le _)))
    unfold Labelling.draw; split; exacts [trivial, fun _ _ => trivial]
  · trivial
  · cases l₀.find? _; swap; trivial
    simp only [Option.elim, serve_map, serve_call, Calling.back, Post.back, Core.right, via_map, via_via]
    exact .map _ (.map _ (.map _ (Costs.iff.2 (calls_via_zero (fun _ => z_call (by simp [markBy, Anchored.family])) _))))
theorem cost_hostBy (u v r : Bool) (x s) : Costs (fun x => (markBy u v r x).toNat)
    (hostBy (X := X) (C := C) (Sd := Sd) (N := N) inn out key T keep x s)
    (midW (weigh u v) u.toNat (2 * u.toNat) 0 (v.toNat + 6 * u.toNat + r.toNat) x) := by
  rcases x with q | ⟨j, late, hid, p, y⟩
  · exact .map _ (cost_low ..)
  simp only [hostBy]; split
  · refine Costs.le ((Costs.serve (w := backW (weigh u v) u.toNat (2 * u.toNat) 0) (n := v.toNat) ?_ (cost_low inn out T keep u v r) _).bind
      fun _ => Costs.bind (n := r.toNat) (m := 0) (.call le_rfl) fun _ => trivial) (by simp [midW])
    exact Costs.bind (m := 0) (Costs.call le_rfl) fun _ => Costs.bind (n := 0) (m := 0) (.map _ (.call le_rfl)) fun _ => .pure _
  · exact .map _ (((cost_seal ..).serve (cost_low inn out T keep u v r) _).le (by simp [midW, weigh]; omega))
end Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Function Entries Anchored
theorem ideal_hidden : IdealHidden := by
  intro X K S F Sh C Sd Z Pf K' V _ _ _ _ _ _ _ _ _ _ inn out key short κ N _ Γ T keep dig le cutA cut first hid E₀ ε A a u l s q d h c real m W
    hκ z set hc h₀ hides sA sC hA hC ord ask hm
  have : ∀ x, Nonempty (V x) := fun x => let ⟨s, _⟩ := E₀.start.support_nonempty; let ⟨r, _⟩ := (E₀.answer x s).support_nonempty; ⟨r.1⟩
  have : ∀ x : Mid X S F Sh C Pf Sd (Bool × F ⊕ Z) N, Nonempty (Mid.Ans X K S F Sh C Pf Sd (Two (fun _ : Bool × F => F) V) N x) := fun x => by
    cases x <;> infer_instance
  have : ∀ x : Anchored.Call (All X S F C Pf Sd (Bool × F ⊕ Z)) X F C N,
      Nonempty (x.Reply (All.Ans X S F C Pf Sd (Two (fun _ : Bool × F => F) V)) K S F Sh C Pf) := fun x => by cases x <;> infer_instance
  have grow {Q α} {R : Q → Type} {p : Prog Q R α} {a o j q d h h'} (c : Counted a o j q d h p) (e : h ≤ h') : Counted a o j q d h' p :=
    ((counting.2.1 _ _ _ p a o).2 j q d h c).1 j q d h' le_rfl le_rfl le_rfl e
  obtain ⟨N', hN⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let n := u + l + (N - 1) * (3 * s + 2)
  let M b := runBy key short dig le cutA cut first hid b A
  have down π b : (M b).via (downMid (both π)) = Anchored.run (c π) dig le cutA cut first hid b (fixHidden (both π) A) :=
    down_run key short dig le cutA cut first hid b (c π) rfl _ (fun _ => rfl) A
  have few (o) : Asks o q d h A := Counted.fewer ask (fun x => by cases x <;> simp) fun x => by cases x <;> simp
  have cost b wp wl wq ws : Costs _ (M b) _ := quiet_by key short dig le cutA cut first hid b hA hC ord wp wl wq ws
  have run b f := counted_by key short dig le cutA cut first hid b hA hC ord (f := f) (fun _ => rfl) (few _)
  have seal' o wp wl wq (x : Mid X S F Sh C Pf Sd (Bool × F ⊕ Z) N) : Costs (backW o wp wl wq)
      (sealedBy inn out key (call x : Server X K S F Sh C Pf Sd (Two (fun _ : Bool × F => F) V) N _))
      (midW o wp wl wq (o .points + (o .args + (wl + 4 * o .proofs))) x) := by
    rcases x with q | ⟨j, l, d, p, y⟩
    exacts [.call le_rfl, by simp only [sealedBy, via_call]; exact cost_seal ..]
  have calls b wp wl wq : Costs (backW (fun _ => 0) wp wl wq) (sealedBy inn out key (M b))
      (wp * N + wl * (l + 3 * a * N) + wq * n + wl * (a * N)) := by
    simpa [sealedBy] using (cost b wp wl wq _).via (seal' (fun _ => 0) wp wl wq)
  have front b f (o) (ho : ∀ x, o x = decide (Anchored.family x = f)) H (e : h + (ind f .args * (a + l) + (N - 1) * (ind f .challenges + 3 * a * ind f .proofs +
      2 * a * ind f .args)) + (ind f .points + (ind f .args + 4 * ind f .proofs)) * (a * N) ≤ H) :
      Fronts o q d H N m n (stored keep (sealedBy inn out key (M b))) := by
    obtain rfl := funext ho
    refine Fronts.stored ⟨?_, Costs.iff.1 ((calls b 1 0 0).mono (fun x => by cases x <;> rfl) (by simp)),
      Costs.iff.1 ((calls b 0 1 0).mono (fun x => by cases x <;> rfl) (by simp [m]; ring_nf; rfl)),
      Costs.iff.1 ((calls b 0 0 1).mono (fun x => by cases x <;> rfl) (by simp))⟩ keep
    have := counted_serve (a' := onPass) (o' := onMark fun x => decide (Anchored.family x = f)) (run b f)
      (host := fun x (u : Unit) => (·, u) <$> sealedBy inn out key (call x))
      (fun | .inl (.pass x), _, _ => ⟨call (Back.pass x), reads_call rfl id, by simp [sealedBy]⟩) ()
      (own_costs (fun x _ hx => Law.calls_map.2 (Costs.iff.1 ((seal' (ind f) 0 0 0 x).mono (fun y => by cases y <;> simp [onMark, backW, Anchored.ind]) ?_)))
        (cost b 0 0 0 (ind f .points + (ind f .args + (0 + 4 * ind f .proofs)))))
    · rw [serve_still] at this
      have := Counted.map this Prod.fst
      simp only [Functor.map_map, id_map'] at this
      exact grow (by simpa [sealedBy] using this) e
    · rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact (hx rfl).elim | exact le_rfl
  let L π := Anchored.labelling (S := S) (C := C) (P := Pf) (Sd := Sd) (c π).E
  let B π b := stored keep (sealed (c π) (Anchored.run (c π) dig le cutA cut first hid b (fixHidden (both π) A)))
  have hB π b : B π b = fixFront (both π) (stored keep (sealedBy inn out key (M b))) := by
    rw [fixFront_stored, fix_sealed inn out key short, down]
  have gen b (t : Fin N) : |avg fun π => fresh (L π) (anchoredWorld E₀) t (teller (L π) T false t (B π b))| ≤ modeFigure 1 W := by
    obtain ⟨e, ct⟩ := callingTeller _ _ _ (Arg X S F Sd) (F ⊕ F) F K _ Z Pf _ (fun _ : Bool × F => F) (Ora.Ans S F C Pf Sd) V N _ _ _ (anchoredCalls (C := C) (P := Pf) (Sd := Sd) inn out) 1 T false t (stored keep (sealedBy inn out key (M b)))
    have f₁ := (ct ..).1 (front b .proofs Sum.isRight (fun x => by rcases x with ((_ | _ | _) | _) | _ <;> rfl) (h + 7 * a * N)
      (by simp [Anchored.ind, hN]; ring_nf; omega))
    have f₂ := (ct ..).2 (front b .args _ (fun x => by rcases x with ((_ | _ | _) | _) | _ <;> rfl) (h + m)
      (by simp [Anchored.ind, hN, m]; ring_nf; omega))
    have := valued_le (modeAnchored X K S F C Sd Pf Z V inn out E₀ t q d _ q d _ m _ h₀ ⟨f₁.1, f₂, f₁.2⟩) hκ z (by omega) le_rfl
      (H := h + N + 2 * m + 7 * a * N + 1) (by omega) (by omega)
    simp only [fixing_eq, e, ← hB] at this
    exact this
  have ent b : |avg fun π => sealing (anchoredWorld E₀) further (fun k => (c π).E k)
      (sealer (c π) T keep (Anchored.run (c π) dig le cutA cut first hid b (fixHidden (both π) A)))| ≤ modeFigure 4 W := by
    have cnt (x y r : Bool) f (hf : ∀ g, weigh x y g ≤ ind f g) := (counted_serve (a' := Sum.elim all Sum.isLeft) (o' := markBy x y r) (run b f)
      (host := hostBy inn out key T keep) (by
        rintro ((c | _ | _ | _ | _) | _) s hx <;> try cases hx
        obtain ⟨g, r, e⟩ := low_passes (N := N) inn out T keep x y r c s.1
        refine ⟨g, ?_, by simp only [hostBy, e, Functor.map_map]⟩
        have k := hf (Anchored.family c)
        have := reads_bind r (f := pure) (n := ind f (Anchored.family c) - weigh x y (Anchored.family c)) fun _ => trivial
        rw [bind_pure, Nat.add_sub_cancel' k] at this
        convert this using 1
        by_cases e : Anchored.family c = f <;> simp [markM, onMark, Anchored.ind, e]) (Base.first T, [])
      (own_costs (fun c s hx => Costs.iff.1 ((cost_hostBy inn out key T keep x y r c s).le (by
        rcases c with (_ | _ | _ | _ | _) | _ <;> first | exact (hx rfl).elim | exact le_rfl)))
        (cost b x.toNat (2 * x.toNat) 0 (y.toNat + 6 * x.toNat + r.toNat)))).map Prod.fst
    have cg {o o' k k'} (c : Counted (Sum.elim all Sum.isLeft) o 1 q d k (sealerBy inn out key T keep (M b))) (e : ∀ x, o x = o' x) (e' : k ≤ k') :
        Counted (Sum.elim all Sum.isLeft) o' 1 q d k' (sealerBy inn out key T keep (M b)) := grow (funext e ▸ c) e'
    have e4 : 4 * (a * N) ≤ m := by simp only [m]; rw [mul_assoc]; omega
    have := valued_le (modeSealing X K S F C Sd Pf Z V inn out E₀ q d (h + N + 2 * m + 7 * a * N) q d (h + 2 * (a * N)) (a * N)
      (sealerBy inn out key T keep (M b)) h₀
      ⟨cg (cnt true false false .proofs fun g => by cases g <;> simp [weigh, Anchored.ind]) (fun x => by rcases x with _ | _ | _ <;> rfl)
        (by simp [Anchored.ind, hN, m]; ring_nf; omega),
      cg (cnt false true true .points fun g => by cases g <;> simp [weigh, Anchored.ind])
        (fun x => by rcases x with _ | (((_ | _ | _) | _) | _) | _ <;> rfl) (by simp [Anchored.ind]),
      Law.calls_map.2 (Costs.iff.1 (((cost b 0 0 0 1).serve (fun x s => (cost_hostBy inn out key T keep false false true x s).le (by
        rcases x with (x | _ | _ | _ | _) | _ <;> first | exact le_rfl | (show weigh false false _ ≤ 0; cases Anchored.family x <;> rfl))) _).mono
        (fun x => by rcases x with _ | _ | _ <;> rfl) (by simp)))⟩) hκ z (by omega) (n' := m) (by omega)
      (H := h + N + 2 * m + 7 * a * N + 1) (by omega) (by omega)
    simp only [fixing_eq, fix_sealer inn out key short, down] at this
    exact this
  have hW := Core.Proof.whole_beside (Core.Proof.whole_beside (Core.Proof.whole_random (oraLaw (S := S) (F := F) (C := C) (P := Pf) (Sd := Sd)))
    (Core.Proof.whole_random (argLaw (X := X) (S := S) (F := F) (Sd := Sd)))) h₀
  have w : anchoredWorld (C := C) (P := Pf) E₀ = Post.world (.random oraLaw) (argLaw (X := X) (S := S) (F := F) (Sd := Sd)) E₀ := by unfold anchoredWorld; congr 1
  have cnt (g : Ora S F C Pf) : Countable (Ora.Ans S F C Pf Sd g) := by rcases g with (_ | _) | _ | _ <;> infer_instance
  let f π b := ∑ t : Fin N, fresh (L π) (anchoredWorld E₀) t (teller (L π) T false t (B π b))
  let g π b := sealing (anchoredWorld E₀) further (fun k => (c π).E k)
    (sealer (c π) T keep (Anchored.run (c π) dig le cutA cut first hid b (fixHidden (both π) A)))
  have point π : |real π false - real π true - ((f π false - f π true) + (g π false - g π true))| ≤
      2 * ε q d h n + 2 * ∑ j : Fin N, lonely (L π) (anchoredWorld (X := X) E₀) j + 2 * (a * N) ^ 2 / 2 ^ 320 := by
    have puts : Law.Calls (· matches .put ..) (fixHidden (both π) A) a := calls_via_one (fun x => by
      rcases x with ((x | x | z) | _ | _ | _ | _ | _) <;> first | trivial | exact Hop.calls_call _ le_rfl) ord.1
    have one b : |real π b - (anchoredWorld E₀).Pr (late (L π) T (B π b)) - f π b| ≤ ε q d h n + ∑ j : Fin N, lonely (L π) (anchoredWorld (X := X) E₀) j := by
      have := first_signed (L π) (Γ π) T (.random oraLaw) argLaw E₀ sup_law (pins (c π))
        (run_true (c π) dig le cutA cut first hid (b := b) set sA sC (fixHidden (both π) A)) keep
      simp only [← w] at this
      refine this.trans (add_le_add ?_ (doubles_namer _ _ keep (Entries.run_named (c π) dig le cutA cut first hid b _) (w ▸ Math.steady_of_whole hW)))
      have asks : Asks Sum.isRight q d h (fixHidden (both π) A) := by
        refine counted_via ask (fun x hx => ?_) fun x hx => ?_ <;> rcases x with ((x | x | z) | _ | _ | _ | _ | _)
        all_goals first | exact reads_call rfl (fun _ => rfl) | exact z_call rfl | trivial
      have ords : Orders (fixHidden (both π) A) a u l := ⟨puts, calls_via_one (fun x => by
        rcases x with ((x | x | z) | _ | _ | _ | _ | _) <;> first | trivial | exact Hop.calls_call _ le_rfl) ord.2.1, calls_via_one (fun x => by
        rcases x with ((x | x | z) | _ | _ | _ | _ | _) <;> first | trivial | exact Hop.calls_call _ le_rfl) ord.2.2⟩
      have fr := ((hiddenLifts X K S F Sh C Sd Z Pf V N (c π) T keep dig le cutA cut first hid b a u l s 0 _ hA hC ords).1 .proofs _ q d h
        (fun x => by rcases x with ((_ | _ | _) | _) | _ <;> rfl) asks).1
      have gp (F' : Below X K S F Sh C Pf Sd V N Prop) {x y n} (f : Fronts Sum.isRight q d h x y n F') := hides π _ _ _ (only (c π).rel)
        (asker (L π) Anchored.Says.pubs F') q d h n ((Math.steady_random oraLaw).beside argLaw) only_valid (asker_lifts _ _ f.counted f.proofs)
      exact max_le (w ▸ gp _ fr) (w ▸ gp _ (fr.map _))
    have two b := late_sub (c π) T keep hid E₀ dig le cutA cut first (fixHidden (both π) A) hc b
    have three := abs_le.1 (last_step (c π) T keep hid E₀ dig le cutA cut first (fixHidden (both π) A) set puts)
    rw [z.block, Nat.cast_pow, Nat.cast_ofNat] at three
    have x := abs_le.1 (one false); have y := abs_le.1 (one true); have := two false; have := two true
    simp only [B, L, g] at *
    rw [abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2, three.1, three.2]
  have lone (j : Fin N) := (lonelyIdeal.1 X K S F C Sd Pf Z V inn out κ j z (by omega)).2 (anchoredWorld E₀)
    (Core.Proof.whole_tabled (by rw [w]; exact hW) _)
  have s₁ : ∑ j : Fin N, avg (fun π => lonely (L π) (anchoredWorld (X := X) E₀) j) ≤ N * (4 / 2 ^ (320 - κ)) := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => lone j).trans_eq ?_; simp
  have s₂ := abs_le.1 (abs_diff_le (gen false) (gen true))
  have near := avg_near point
  simp only [avg_add, avg_const, avg_mul, avg_sub, avg_sum, f, g] at near
  rw [Fintype.card_fin, Finset.sum_sub_distrib] at s₂
  have e₁ := abs_le.1 (ent false); have e₂ := abs_le.1 (ent true)
  refine le_trans (le_of_eq (congrArg abs (avg_sub ..))) (near.trans ?_)
  have k : ∀ x y y' μ ν : ℝ, -μ ≤ x ∧ x ≤ μ → -ν ≤ y ∧ y ≤ ν → -ν ≤ y' ∧ y' ≤ ν → |x + (y - y')| ≤ μ + 2 * ν := fun x y y' μ ν a b c =>
    abs_le.2 ⟨by linarith [a.1, b.1, c.2], by linarith [a.2, b.2, c.1]⟩
  refine (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left s₁ zero_le_two)) le_rfl) (k _ _ _ _ _ s₂ e₁ e₂)).trans_eq ?_
  ring
end Vrf.Transparency.Post
