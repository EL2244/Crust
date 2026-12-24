import Vrf.Transparency.Quantum.Statement.HiddenLifts
import Vrf.Transparency.Quantum.Proof.Hidden.Top
import Vrf.Transparency.Quantum.Proof.Lifts
import Vrf.Transparency.Main.HiddenCounts
/-! # The reductions of Theorem 4 keep superposition -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Function Anchored
section General
variable {Q Q' α β σ : Type} {A : Q → Type} {A' : Q' → Type} {a o : Q → Bool} {a' o' : Q' → Bool} {j q d h n k : ℕ}
  {host : (x : Q) → σ → Prog Q' A' (A x × σ)} {p : Prog Q A α} {w v : Q → ℕ}
theorem spends_leaves {p : Prog Q' A' α} {c m : ℕ} {I : α → Prop} {T} (hc : Law.Calls o' p c) (l : Leaves I p) (e : c + m ≤ n)
    (hT : ∀ r m', I r → m ≤ m' → T r m') : Law.Spends o' p n T := by
  induction p generalizing n c with
  | ret a => exact hT _ _ l (by omega)
  | draw d k ih => exact fun b hb => ih b (hc b hb) (l b) e
  | ask x k ih => have := hc.1; exact ⟨by omega, fun r => ih r (hc.2 r) (l r) (by omega)⟩
theorem own_store {Inv : ℕ → σ → Prop} {μ : σ → ℕ} (hv : ∀ x, a x → v x = 0)
    (step : ∀ x s k, ¬ a x → v x ≤ k → Inv k s → ∃ c d, Costs (fun y => (o' y).toNat) (host x s) c ∧
      Leaves (fun r => Inv (k - v x) r.2 ∧ μ r.2 ≤ d) (host x s) ∧ c + d ≤ w x + μ s)
    (hp : Costs w p n) (hk : Costs v p k) {s : σ} (i : Inv k s) : Law.Own a o' host p s (n + μ s) := by
  induction p generalizing n k s with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (hp b hb) (hk b hb) i
  | ask x f ih =>
    unfold Law.Own; split <;> rename_i hx
    · exact fun r => (ih r (hp.2 r) (by simpa [hv x hx] using hk.2 r) i).mono (by omega)
    · obtain ⟨c, d, hc, l, e⟩ := step x s k hx hk.1 i
      exact spends_leaves (m := n - w x + d) (Costs.iff.1 hc) l (by have := hp.1; omega) fun r m' i' e' =>
        (ih r.1 (hp.2 _) (hk.2 _) i'.1).mono (by have := i'.2; omega)
theorem own_costs (hh : ∀ x s, ¬ a x → Law.Calls o' (host x s) (w x)) (hp : Costs w p n) (s : σ) : Law.Own a o' host p s n :=
  own_store (Inv := fun _ _ => True) (μ := fun _ => 0) (v := fun _ => 0) (k := 0) (fun _ _ => rfl)
    (fun x s _ hx _ _ => ⟨_, 0, Costs.iff.2 (hh x s hx), leaves_mono (Hop.leaves_true _) fun _ _ => ⟨trivial, le_rfl⟩, le_rfl⟩) hp
    ((Costs.iff.2 (calls_none p)).mono (fun _ => le_rfl) le_rfl) trivial
theorem counted_from [∀ x, Nonempty (A x)] [Nonempty α] (c : Counted a o j q d h p) (pt : Passes a o a' o' host) {first : Prog Q' A' σ}
    {I : σ → Prop} (hf : Law.Calls o' first 0) (l : Leaves I first) (own : ∀ s, I s → Law.Own a o' host p s n) :
    Counted a' o' j q d (h + n) (first >>= fun s => Prod.fst <$> p.serve host s) := by
  have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p c
  have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨σ, fun _ => ((), ·) <$> first, host, fun a _ => pure a⟩ _ _ a' o'
    j q d h 1 0 n 0 played pt (fun _ => spends_leaves (m := 0) (I := fun y : Unit × σ => I y.2) (Law.calls_map.2 hf) (Hop.leaves_bind (f := fun s => pure ((), s)) l fun _ i => i) le_rfl
      fun y _ i _ => own y.2 i) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show 0 + n + 0 + 1 * h = h + n by ring] at this
  simp only [Quantum.Code.run, bind_map_left] at this
  exact this
end General
variable {X Key S F Sh C Sd Z P α : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool) (cutA : List (AnchorRow F) → List (List (AnchorRow F)))
  (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh))) (first : ℕ) (hidden : X → Prop) (b : Bool) [Inhabited C] [NeZero N]
  {a u l s : ℕ} {A : Anchored.Attacker X Key S F Sh C P Sd V N}
  (hA : ∀ r, r.length ≤ a → (cutA r).length ≤ s) (hC : ∀ r, r.length ≤ a → (cut r).length ≤ s) (h : Orders A a u l)
def asked (o : Family → ℕ) (wl wq ws : ℕ) : Anchored.Call (All X S F C P Sd Z) X F C N → ℕ | .pass _ => 0 | x => callW o wl wq ws x
def fund (o : Family → ℕ) (a s wp wl wq ws : ℕ) (t : Desk X Key S F C N) : ℕ := if t.dead then 0 else
  (N - 1 - t.gen) * (wq + (wp + (a * wl + (a * ws + (wq + (o .challenges + (2 * a * (o .args + wl) + 3 * s * wq)))))))
include h in
theorem cost_asked (o wl wq ws) : Costs (asked o wl wq ws) A ((o .args + wl + ws) * a + wq * u + (o .args + wl + wq) * l) :=
  ((((Costs.iff.2 h.1).mul (o .args + wl + ws)).add ((Costs.iff.2 h.2.1).mul wq)).add ((Costs.iff.2 h.2.2).mul (o .args + wl + wq))).mono
    (fun x => by cases x <;> simp [asked, callW]) le_rfl
include hA hC h
theorem cost_quiet (wp wl wq ws) : Costs (midW (fun _ => 0) wp wl wq ws) (Anchored.run c dig le cutA cut first hidden b A)
    (wp * N + wl * (l + 3 * a * N) + wq * (u + l + (N - 1) * (3 * s + 2)) + ws * (a * N)) := by
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  refine Costs.le ((cost_back _).bind fun p => .map _ (Costs.le (m := (wl + ws) * a + wq * u + (wl + wq) * l +
    M * (wq + (wp + (a * wl + (a * ws + (wq + (2 * a * wl + 3 * s * wq))))))) (Costs.serve_store (Inv := fun k (t : Desk X Key S F C N) =>
    t.slots.length ≤ t.items.length ∧ t.items.length + k ≤ a) (s := ⟨0, p, [], [], fun _ => [], false⟩) (w := callW (fun _ => 0) wl wq ws) (v := putW)
    (μ := fund (fun _ => 0) a s wp wl wq ws) (fun q t k => cost_step (o := fun _ => 0) (wp := wp) (wl := wl) (wq := wq) (ws := ws) (s := s) c dig le cutA cut first hidden hA hC q t k)
    ((cost_asked h (fun _ => 0) wl wq ws).mono (fun x => by cases x <;> simp [asked, callW]) le_rfl)
    ((Costs.iff.2 h.1).mono (fun x => by cases x <;> rfl) le_rfl) (by simp)) (by simp [fund, hM]))) ?_
  simp only [backW, hM, Nat.add_sub_cancel]; ring_nf; omega
def passM : Mid X S F Sh C P Sd Z N → Bool := Sum.elim onPass fun _ => false
def markM (o : All X S F C P Sd Z → Bool) : Mid X S F Sh C P Sd Z N → Bool := Sum.elim (onMark o) fun _ => false
variable [Nonempty Key] [Nonempty S] [Nonempty Sd] [∀ z, Nonempty (V z)]
omit hA hC h [Inhabited C] [NeZero N] in
instance (g : Ora S F C P) : Nonempty (Ora.Ans S F C P Sd g) := by rcases g with (_ | _) | _ | _ <;> infer_instance
omit hA hC h [Inhabited C] [NeZero N] in
instance : Nonempty (Pub S F) := ⟨⟨false, Classical.arbitrary _, 0, 0, 1, 0⟩⟩
theorem counted_run {f o q d k} (ho : ∀ x, o x = decide (family x = f)) (hq : Asks o q d k A) :
    Counted passM (markM o) 1 q d (k + (ind f .args * (a + l) + (N - 1) * (ind f .challenges + 2 * a * ind f .args)))
      (Anchored.run c dig le cutA cut first hidden b A) := by
  have : ∀ x : Anchored.Call (All X S F C P Sd Z) X F C N, Nonempty (x.Reply (All.Ans X S F C P Sd V) Key S F Sh C P) := fun x => by
    cases x <;> infer_instance
  have e : (fun y => (markM (Sh := Sh) (N := N) o y).toNat) = midW (ind f) 0 0 0 0 := funext fun y => by
    rcases y with (_ | _ | _ | _ | _) | _ <;> simp [markM, onMark, midW, backW, ho, Anchored.ind]
  have := counted_from (a' := passM) (o' := markM o) hq (host := server c dig le cutA cut first hidden b)
    (fun | .pass x, s, _ => ⟨_, reads_call rfl id, rfl⟩) (first := (fun p => ⟨0, p, [], [], fun _ => [], false⟩) <$> back' (.pub 0 (first ≤ 0)))
    (I := fun t => t.items = [] ∧ t.slots = [] ∧ t.gen.val = 0 ∧ t.dead = false) (Law.calls_map.2 (z_call rfl)) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    fun t i => (own_store (Inv := fun k (t : Desk X Key S F C N) => t.slots.length ≤ t.items.length ∧ t.items.length + k ≤ a) (v := putW)
      (μ := fund (ind f) a s 0 0 0 0) (fun x hx => by cases x <;> first | rfl | cases hx) (fun x t k hx hv i => by
        obtain ⟨y, z, h₁, h₂, h₃⟩ := cost_step (o := ind f) (wp := 0) (wl := 0) (wq := 0) (ws := 0) (b := b) (V := V) c dig le cutA cut first hidden hA hC x t k hv i
        exact ⟨y, z, e ▸ h₁, h₂, by cases x <;> first | exact h₃ | exact (hx rfl).elim⟩)
      (cost_asked h (ind f) 0 0 0) ((Costs.iff.2 h.1).mono (fun x => by cases x <;> rfl) le_rfl) (by simp [i])).mono
      (m := ind f .args * (a + l) + (N - 1) * (ind f .challenges + 2 * a * ind f .args)) (by simp [i, fund]; ring_nf; rfl)
  simpa [Anchored.run] using this
omit hA hC h
variable [Fintype Key] [Fintype S] [Fintype Sd] (T : Tester (Anchored.Says S F Sh) (Key × Key) P V) (keep : Bool)
/-- The host of the distinguisher on entry keys. -/
def sealHost : (x : Mid X S F Sh C P Sd Z N) → Base (Arg X S F Sd) F Key (Pub S F) N T × List (Pk S F × F) →
    Prog (All X S F C P Sd Z ⊕ Pk S F × F) (Two (All.Ans X S F C P Sd V) fun _ => Option (Fin 4 → F))
      (Mid.Ans X Key S F Sh C P Sd V N x × Base (Arg X S F Sd) F Key (Pub S F) N T × List (Pk S F × F))
  | .inl q, s => (fun r => (r.1, r.2, s.2)) <$> left (base (Anchored.labelling c.E) T keep q s.1)
  | .inr (j, late, hid, p, y), s => if late ∧ hid ∧ (p, y) ∉ s.2 then do
      let r ← left ((do pure (← points p y, ← firstPoint p y) : Below X Key S F Sh C P Sd V N _).serve (base (Anchored.labelling c.E) T keep) s.1)
      let v : Option (Fin 4 → F) ← call (Sum.inr (p, y))
      pure ((c.cut 0, Fin.cons r.1.2 r.1.1, v.getD 0), r.2, (p, y) :: s.2)
    else (fun r => (r.1, r.2, (p, y) :: s.2)) <$> left ((do sealAt c j late p y (← points p y)).serve (base (Anchored.labelling c.E) T keep) s.1)
omit [NeZero N]
theorem sealer_eq (M : Server X Key S F Sh C P Sd V N Prop) : sealer c T keep M = Prod.fst <$> M.serve (sealHost c T keep) (Base.first T, []) := by
  simp only [sealer, settled_eq]; congr 2; funext x s
  rcases x with q | ⟨j, late, hid, p, y⟩ <;> simp only [sealHost, left, via_serve]
theorem cost_base {f ns} (hs : ∀ s u, Law.Calls all (T.simulate s u) ns) (q : BQ X S F Sh C P Sd Z N) (s) :
    Costs (fun x => ind f (family x))
    (base (N := N) (Anchored.labelling (C := C) (P := P) (Sd := Sd) c.E) T keep q s)
    (backW (X := X) (ind f) (2 * ind f .keys) (2 * ind f .keys + ind f .args) (ind f .proofs * ns) q) := by
  have ll {β m} {p : Prog _ (Ora.Ans S F C P Sd) β} (h : Costs (fun x => tellW (X := X) (Sd := Sd) Z f (.pass (.inl x))) p m) :
      Costs (fun x => ind f (family x)) (left (left p) : Prog _ (All.Ans X S F C P Sd V) β) m :=
    (h.via (w' := fun x => ind f (family (Z := Z) (.inl x))) fun _ => .call le_rfl).via fun _ => .call le_rfl
  have key (j : ℕ) (o) : Costs (fun x => ind f (family x)) (left (left ((Anchored.labelling (C := C) (P := P) (Sd := Sd) c.E).key j o)) :
      Prog _ (All.Ans X S F C P Sd V) _) (2 * ind f .keys) := ll (by cases o; exacts [(cost_keys c j).1, trivial])
  have fake (j : ℕ) (o) : Costs (fun x => ind f (family x)) (left (left ((Anchored.labelling (C := C) (P := P) (Sd := Sd) c.E).keyless j o)) :
      Prog _ (All.Ans X S F C P Sd V) _) (2 * ind f .keys) := ll (by cases o; exacts [(cost_keys c j).2, trivial])
  rcases q with ((x | z) | ⟨j, _ | _⟩ | ⟨j, _ | _, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [base, backW]
  · exact .map _ (.call le_rfl)
  · refine .map _ ?_; unfold Tester.answer; cases T.set _ _ z; exacts [.call le_rfl, trivial]
  · exact .map _ (key ..)
  · exact .map _ (fake ..)
  · exact (key ..).bind fun _ => .map _ (.call le_rfl)
  · refine (fake ..).bind fun _ => .map _ ?_
    unfold Labelling.draw; split; exacts [trivial, fun _ _ => trivial]
  · trivial
  · cases s.1.find? _; exacts [.map _ ((Costs.of_calls _ (hs _ _)).via fun _ => .call le_rfl), trivial]
theorem cost_host {w : All X S F C P Sd Z → ℕ} {o wp wl wq} (r : ℕ)
    (hb : ∀ (q : BQ X S F Sh C P Sd Z N) s, Costs w (base (N := N) (Anchored.labelling (C := C) (P := P) (Sd := Sd) c.E) T keep q s) (backW (X := X) o wp wl wq q)) (x s) :
    Costs (Sum.elim w fun _ => r) (sealHost (N := N) c T keep x s) (midW o wp wl wq (o .points + (o .args + wl) + r) x) := by
  have ll {β m} {p : Prog _ (All.Ans X S F C P Sd V) β} (h : Costs w p m) : Costs (Sum.elim w fun _ => r)
    (left p : Prog _ (Two _ fun _ : Pk S F × F => Option (Fin 4 → F)) β) m := h.via fun _ => .call le_rfl
  rcases x with q | ⟨j, late, hid, p, y⟩
  · exact .map _ (ll (hb q _))
  simp only [sealHost]; split
  · refine (ll (Costs.serve (w := backW o wp wl wq) (n := o .points + (o .args + wl)) ?_ hb _)).bind fun _ => Costs.bind (m := 0) (.call le_rfl) fun _ => trivial
    exact (Costs.call le_rfl).bind fun _ => Costs.le (n := o .args + 0) (Costs.bind (.map _ (.call le_rfl)) fun _ => .pure _) (by omega)
  · exact .map _ ((ll ((cheap_seal c j late hid p y (.inl rfl)).1.serve hb _)).le (Nat.le_add_right ..))
theorem apart (M : Server X Key S F Sh C P Sd V N Prop) : Leaves (·.2.Nodup) (places (sealer c T keep M)) := by
  have lp {β} (p : Prog _ (All.Ans X S F C P Sd V) β) (l : List (Pk S F × F)) : (left p : Prog _ (Two _ fun _ : Pk S F × F => Option (Fin 4 → F)) β).serve
      (fun c l => (·, c.getRight?.toList ++ l) <$> call c) l = (·, l) <$> left p := by
    rw [left, serve_via, ← serve_still]; simp
  rw [places, sealer_eq, serve_map, serve_serve_pair, Functor.map_map]
  refine Hop.leaves_bind (leaves_serve (Inv := fun u => u.2 ⊆ u.1.2 ∧ u.2.Nodup) ?_ M ⟨fun _ => id, .nil⟩) fun _ i => i.2
  rintro (q | ⟨j, late, hid, p, y⟩) ⟨⟨s, l⟩, l'⟩ i <;> simp only [sealHost]
  · simp only [serve_map, lp, Functor.map_map]; exact Hop.leaves_map _ fun _ => i
  split <;> rename_i e
  · simp only [serve_seq, lp, serve_call, bind_map_left, _root_.map_bind, serve_pure, map_pure]
    exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
      ⟨List.cons_subset_cons _ i.1, List.nodup_cons.2 ⟨fun h => e.2.2 (i.1 h), i.2⟩⟩
  · simp only [serve_map, lp, Functor.map_map]; exact Hop.leaves_map _ fun _ => ⟨List.subset_cons_of_subset _ i.1, i.2⟩
end Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Function Entries Anchored
theorem hiddenLifts : HiddenLifts := by
  intro X Key S F Sh C Sd Z P _ _ _ _ _ _ _ _ _ _ V _ N _ c T keep dig le cutA cut first hidden b a u l s ns A hA hC h M m n
  have cost wp wl wq ws : Costs _ M _ := cost_quiet c dig le cutA cut first hidden b hA hC h wp wl wq ws
  have : ∀ x : Mid X S F Sh C P Sd Z N, Nonempty (Mid.Ans X Key S F Sh C P Sd V N x) := fun x => by cases x <;> infer_instance
  have grow {Q α} {R : Q → Type} {p : Prog Q R α} {a o j q d h h'} (c : Counted a o j q d h p) (e : h ≤ h') : Counted a o j q d h' p :=
    ((counting.2.1 _ _ _ p a o).2 j q d h c).1 j q d h' le_rfl le_rfl le_rfl e
  have seal' o wp wl wq (x : Mid X S F Sh C P Sd Z N) : Costs (backW o wp wl wq) (sealed c (call x : Server X Key S F Sh C P Sd V N _))
      (midW o wp wl wq (o .points + (o .args + wl)) x) := by
    rcases x with q | ⟨j, l, d, p, y⟩; exacts [(cheap_call q).1, by simpa [sealed] using (cheap_seal c j l d p y (.inl rfl)).1]
  have calls wp wl wq : Costs (backW (fun _ => 0) wp wl wq) (sealed c M)
      (wp * N + wl * (l + 3 * a * N) + wq * (u + l + (N - 1) * (3 * s + 2)) + wl * (a * N)) := by
    simpa [sealed] using (cost wp wl wq _).via (seal' (fun _ => 0) wp wl wq)
  obtain ⟨N', hN⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  refine ⟨fun f o q d k ho hq => ?_, ?_, apart c T keep M⟩
  · intro own' below
    have run := counted_run c dig le cutA cut first hidden b hA hC h ho hq
    have io x : (o x).toNat = ind f (family x) := by rw [ho]; rfl
    refine ⟨⟨?_, Costs.iff.1 ((calls 1 0 0).mono (fun x => by cases x <;> rfl) (by simp)),
      Costs.iff.1 ((calls 0 1 0).mono (fun x => by cases x <;> rfl) (by simp [m]; ring_nf; rfl)),
      Costs.iff.1 ((calls 0 0 1).mono (fun x => by cases x <;> rfl) (by simp [n]))⟩, fun r hs => ?_⟩
    · have := counted_serve (a' := onPass) (o' := onMark o) run (host := fun x (u : Unit) => (·, u) <$> sealed c (call x))
        (fun | .inl (.pass x), _, _ => ⟨call (Back.pass x), reads_call rfl id, by simp [sealed]⟩) ()
        (own_costs (fun x _ hx => Law.calls_map.2 (Costs.iff.1 ((seal' (ind f) 0 0 0 x).mono (fun y => by cases y <;> simp [onMark, backW, io]) ?_)))
          (cost 0 0 0 (ind f .points + ind f .args)))
      · rw [serve_still] at this
        have := Counted.map this Prod.fst
        simp only [Functor.map_map, id_map'] at this
        refine grow (by simpa [sealed] using this) ?_
        cases f <;> simp [Anchored.ind, own', hN] <;> ring_nf <;> omega
      · rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact (hx rfl).elim | exact le_rfl
    · rw [sealer_eq]
      refine grow (Counted.map (counted_serve (a' := Sum.isLeft) (o' := Sum.elim o fun _ => r) run (host := sealHost c T keep) ?_ _
        (own_costs (fun x s hx => Costs.iff.1 ((cost_host c T keep r.toNat (cost_base c T keep (f := f) hs) x s).mono
          (fun y => by cases y <;> simp [io]) ?_)) (cost (2 * ind f .keys) (2 * ind f .keys + ind f .args) (ind f .proofs * ns)
            (ind f .points + (ind f .args + (2 * ind f .keys + ind f .args)) + r.toNat)))) _) ?_
      · rintro ((x | _ | _ | _ | _) | _) s hx <;> try cases hx
        rcases x with x | z
        · exact ⟨call (Sum.inl (Sum.inl x)), reads_call rfl id, by simp [sealHost, base]⟩
        · refine ⟨left (own (T.answer s.1.2.2.1 (rightNow T s.1.2.1.keys s.1.2.2 z) z)), ?_, by simp [sealHost, base]⟩
          unfold Tester.answer; cases T.set _ _ z; exacts [reads_call (x := Sum.inl (Sum.inr z)) rfl id, trivial]
      · rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact (hx rfl).elim | exact le_rfl
      · cases f <;> simp [Anchored.ind, own', below, m, n, hN] <;> ring_nf <;> omega
  · rw [sealer_eq]
    exact Law.calls_map.2 (Costs.iff.1 (((cost 0 0 0 1).serve (cost_host c T keep (w := fun _ => 0) (o := fun _ => 0) (wp := 0) (wl := 0) (wq := 0) 1
      (fun _ _ => .zero _ (fun _ => rfl) _)) _).mono (fun x => by cases x <;> rfl) (by simp)))
end Vrf.Transparency.Post
