import Vrf.Transparency.Quantum.Statement.PrimitiveHidden
import Vrf.Transparency.Quantum.Proof.Primitive.Whole
import Vrf.Transparency.Quantum.Proof.Hidden.Bound
/-! # The anchored server with calls to the permutation -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Alternating Function Anchored
variable {X K S F Sh C Sd Z P α β : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
  (key : F → K) (short : F →+ Sh) (dig : Placed S F C → F) (le : F → F → Bool) (cutA : List (AnchorRow F) → List (List (AnchorRow F)))
  (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh))) (first : ℕ) (hidden : X → Prop) (b : Bool)
local notation "V'" => Two (fun _ : Bool × F => F) V
/-- The end of `carry`, after the challenge. -/
def rest (c : Cipher K F Sh) (t : Desk X K S F C N) (j : Fin N) (p : Pub S F) (r : List (Slot X K S F C × Item F C × Opening K C))
    (known : Option P × Option P) (γ : (Fin 4 → F) × Sd) : Server X K S F Sh C P Sd V N (Option (Turn S F Sh C P) × Desk X K S F C N) := do
  let late := decide (first ≤ j)
  let old := t.items.mergeSort fun a a' => le a.y a'.y
  let new := (r.map (·.2.1)).mergeSort fun a a' => le a.y a'.y
  let anchors := new.map fun a => (a.y, a.entry, a.takes.1)
  let m ← each (old.length + new.length) fun i => do
    let a ← hashOf (.mask γ.2 i); let z : F ← back' (.label j late (.mask γ.2 i)); pure (a, z)
  let rows := old.zipIdx.map (carryRow c dig t.pub γ.1 m true)
  let rows' := (new.zipIdx old.length).map (carryRow c dig p γ.1 m false)
  let π₁ ← (cut rows).mapM fun l => back' (.prove (.carry t.pub p γ.1 l) t.gen j late)
  let π₂ ← (cut rows').mapM fun l => back' (.prove (.carry p p γ.1 l) j j late)
  let π₃ ← (cutA (new.map (·.anchorRow))).mapM fun l => back' (.prove (.anchors p l) j j late)
  pure (some (p, anchors, known, (rows ++ rows').map (·.share), π₁ ++ π₂ ++ π₃), turned le t j p r)
def asks' (t : Desk X K S F C N) (p : Pub S F) (r : List (Slot X K S F C × Item F C × Opening K C)) (known : Option P × Option P) :
    Server X K S F Sh C P Sd V N ((Fin 4 → F) × Sd) := back' (.pass (Sum.inl (Sum.inl (Sum.inr (Sum.inr (pk t.pub, pk p,
      (t.items.mergeSort fun a a' => le a.y a'.y).map fun a => (a.y, a.entry),
      ((r.map (·.2.1)).mergeSort fun a a' => le a.y a'.y).map fun a => (a.y, a.entry, a.takes.1), known))))))
theorem carry_rest (c : Cipher K F Sh) (π₀ t j p r) : carry (X := X) (V := V) (P := P) (Sd := Sd) (N := N) c dig le cutA cut first π₀ t j p r =
    back' (.prove (.direct p []) j j (first ≤ j)) >>= fun π => asks' le t p r (π₀, π) >>= rest dig le cutA cut first c t j p r (π₀, π) := rfl
def arg (γ : Fin 4 → F) (l : Link F) : F := γ 0 * l.1 + γ 1 * l.2.1 + γ 2 * l.2.2 + γ 3
def links (t : Desk X K S F C N) (r : List (Slot X K S F C × Item F C × Opening K C)) : List (Link F) :=
  t.items.map (·.gives) ++ t.items.map (·.takes) ++ r.map (·.2.1.takes)
def plainly (g : F → F) : Cipher K F Sh := ⟨fun _ => 1, key, g, short⟩
theorem rest_congr {c c' : Cipher K F Sh} (hs : c.short = c'.short) (t j p r known) (γ : (Fin 4 → F) × Sd)
    (h : ∀ l ∈ links t r, c.P (arg γ.1 l) = c'.P (arg γ.1 l)) :
    rest (X := X) (V := V) (P := P) (N := N) dig le cutA cut first c t j p r known γ = rest dig le cutA cut first c' t j p r known γ := by
  have g l (i : l ∈ links t r) : c.G γ.1 l = c'.G γ.1 l := by unfold Cipher.G; rw [hs]; exact congrArg _ (h l i)
  have a {n} (m : Fin n → F × F) : (t.items.mergeSort fun a a' => le a.y a'.y).zipIdx.map (carryRow c dig t.pub γ.1 m true) =
      (t.items.mergeSort fun a a' => le a.y a'.y).zipIdx.map (carryRow c' dig t.pub γ.1 m true) := List.map_congr_left fun x i => by
    have := List.mem_mergeSort.1 (List.fst_mem_of_mem_zipIdx i)
    simp only [carryRow, hs, g _ (show x.1.gives ∈ links t r by simp only [links, List.mem_append, List.mem_map]; exact .inl (.inl ⟨_, this, rfl⟩)),
      g _ (show x.1.takes ∈ links t r by simp only [links, List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, this, rfl⟩))]
  have a' {n} (m : Fin n → F × F) (k) : (((r.map (·.2.1)).mergeSort fun a a' => le a.y a'.y).zipIdx k).map (carryRow c dig p γ.1 m false) =
      (((r.map (·.2.1)).mergeSort fun a a' => le a.y a'.y).zipIdx k).map (carryRow c' dig p γ.1 m false) := List.map_congr_left fun x i => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.mem_mergeSort.1 (List.fst_mem_of_mem_zipIdx i))
    simp only [carryRow, hs, g _ (show x.1.takes ∈ links t r by simp only [links, List.mem_append, List.mem_map]; exact .inr ⟨_, hy, by rw [e]⟩),
      Bool.false_eq_true, if_false]
  simp only [rest, a, a']
def look (l : List F) : Server X K S F Sh C P Sd V' N (F → F) :=
  (fun v x => (v.lookup x).getD 0) <$> l.mapM fun x => (x, ·) <$> (back' (.pass (Sum.inr (Sum.inl (true, x)))) : Server X K S F Sh C P Sd V' N F)
variable [Inhabited C]
/-- The server, which reads `G` by calls to the permutation. -/
def serverBy : (q : Anchored.Call (All X S F C P Sd (Bool × F ⊕ Z)) X F C N) → Desk X K S F C N →
    Server X K S F Sh C P Sd V' N (q.Reply (All.Ans X S F C P Sd V') K S F Sh C P × Desk X K S F C N)
  | .rotate e, t => if h : ¬ t.dead ∧ t.gen.val + 1 < N then do
      let j : Fin N := ⟨_, h.2⟩
      let π₀ ← back' (.prove (.direct t.pub []) t.gen t.gen (first ≤ t.gen))
      let p : Pub S F ← back' (.pub j (first ≤ j))
      let ys ← labels first j t.slots
      if Anchored.Clash t ys then pure (none, { t with dead := true }) else
        anchors dig first hidden j p e (t.slots.zip ys) >>= fun r => back' (.prove (.direct p []) j j (first ≤ j)) >>= fun π =>
          asks' le t p r (π₀, π) >>= fun γ => look ((links t r).map (arg γ.1)) >>= fun g =>
            rest dig le cutA cut first (plainly key short g) t j p r (π₀, π) γ
      else pure (none, t)
  | q, t => server (plainly key short id) dig le cutA cut first hidden b q t
def runBy [NeZero N] (A : Anchored.Attacker X K S F Sh C P Sd V' N) : Server X K S F Sh C P Sd V' N Prop := do
  let p : Pub S F ← back' (.pub 0 (first ≤ 0))
  Prod.fst <$> A.serve (serverBy key short dig le cutA cut first hidden b) ⟨0, p, [], [], fun _ => [], false⟩
def downMid (g : Bool × F → F) : (x : Mid X S F Sh C P Sd (Bool × F ⊕ Z) N) → Server X K S F Sh C P Sd V N (Mid.Ans X K S F Sh C P Sd V' N x)
  | .inl (.pass (.inr (.inl c))) => pure (g c) | .inl (.pass (.inr (.inr z))) => back' (.pass (.inr z))
  | .inl (.pass (.inl x)) => back' (.pass (.inl x)) | .inl (.pub j l) => back' (.pub j l) | .inl (.label j l x) => back' (.label j l x)
  | .inl (.key j) => back' (.key j) | .inl (.prove s j j' l) => back' (.prove s j j' l) | .inr x => call (Sum.inr x)
omit [Inhabited C] in
theorem via_each {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (h : (x : Q) → Prog Q' A' (A x)) :
    ∀ (n : ℕ) (f : Fin n → Prog Q A α), (each n f).via h = each n fun i => (f i).via h
  | 0, _ => rfl
  | n + 1, f => by simp only [each_succ, via_bind, via_each h n]; rfl
theorem down_run [NeZero N] (c : Cipher K F Sh) (hs : c.short = short) (g : Bool × F → F) (hg : ∀ x, c.P x = g (true, x))
    (A : Anchored.Attacker X K S F Sh C P Sd V' N) :
    (runBy key short dig le cutA cut first hidden b A).via (downMid g) = Anchored.run c dig le cutA cut first hidden b (fixHidden g A) := by
  have pl j p x y z k com e : (place dig first hidden j p x y z k com e : Server X K S F Sh C P Sd V' N _).via (downMid g) =
    place dig first hidden j p x y z k com e := by simp only [place, via_bind, via_call, downMid, via_pure]
  have lk (l : List F) : (look l : Server X K S F Sh C P Sd V' N _).via (downMid g) = pure fun x => ((l.map fun y => (y, g (true, y))).lookup x).getD 0 := by
    have : (l.mapM fun x => (pure (x, g (true, x)) : Server X K S F Sh C P Sd V N _)) = pure (l.map fun y => (y, g (true, y))) := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.mapM_cons, ih]; rfl
    simp only [look, via_map, via_loop, back', via_call, downMid, map_pure]; erw [this]; rfl
  simp only [runBy, Anchored.run, fixHidden, via_bind, via_map, via_serve, serve_via, back', via_call, downMid]
  congr 1; funext p; congr 2; funext q t
  rcases q with ((x | x | z) | ⟨new, x₀, x₁, com, e⟩ | ys | x | e | j) <;> simp only [serverBy, serve_call]
  · simp only [server, back', via_map, via_call, downMid]
  · simp only [server, back', via_map, via_call, downMid]; rfl
  · simp only [server, back', via_map, via_call, downMid]
  · rw [server_put, server_put]; split; rfl
    cases t.slots.find? _ <;> simp only [Option.elim, Anchored.join, renew, hashOf, back', via_bind, via_map, via_call, downMid]
    · congr 1; funext; congr 1; funext; split; rfl; simp only [via_map, pl]
    · split; rfl; simp only [via_map, pl]
  · rw [server, server]; split; rfl; simp only [back', via_map, via_call, downMid]
  · rw [server, server]; split; rfl; simp only [hashOf, back', via_map, via_bind, via_call, downMid, via_pure]
  · rw [server_rotate]; split; swap; rfl
    simp only [turn, labels, anchors, back', via_bind, via_call, downMid, via_loop]
    congr 1; funext; congr 1; funext; congr 1; funext; split; rfl
    simp only [via_bind, via_loop, via_map, pl, carry_rest, asks', back', via_call, downMid, lk, pure_bind]
    congr 1; funext r; congr 1; funext; refine congrArg (_ >>= ·) (funext fun γ => ?_)
    refine Eq.trans ?_ (rest_congr dig le cutA cut first (c' := c)
      (c := plainly key short fun x => ((((links t r).map (arg γ.1)).map fun y => (y, g (true, y))).lookup x).getD 0) hs.symm t _ _ r _ γ ?_)
    · simp only [rest, via_bind, via_each, via_loop, hashOf, back', via_map, via_call, downMid, via_pure]
    · intro l i
      have : ∀ (L : List F) (x), x ∈ L → (L.map fun y => (y, g (true, y))).lookup x = some (g (true, x)) := by
        intro L x; induction L with
        | nil => nofun
        | cons a L ih =>
          intro m; by_cases e : x = a
          · subst e; simp
          · simpa [List.lookup_cons, beq_false_of_ne e] using ih ((List.mem_cons.1 m).resolve_left e)
      simp only [plainly, this _ _ (List.mem_map_of_mem i), Option.getD_some, hg]
  · rw [server, server]; split; simp only [back', via_map, via_call, downMid]; rfl

/-! ## Counts -/
variable {a u l s : ℕ} (hA : ∀ r, r.length ≤ a → (cutA r).length ≤ s) (hC : ∀ r, r.length ≤ a → (cut r).length ≤ s)
/-- The calls for `G` are charged to the challenge. -/
def more (o : Anchored.Family → ℕ) (a : ℕ) : Anchored.Family → ℕ | .challenges => o .challenges + 3 * a * o .proofs | f => o f
include hA hC
theorem step_by {o wp wl wq ws} (q) (t : Desk X K S F C N) (k : ℕ) (v : putW q ≤ k) (i : t.slots.length ≤ t.items.length ∧ t.items.length + k ≤ a) :
    ∃ x d, Costs (midW o wp wl wq ws) (serverBy (V := V) (P := P) (Sd := Sd) key short dig le cutA cut first hidden b q t) x ∧
      Leaves (fun r => (r.2.slots.length ≤ r.2.items.length ∧ r.2.items.length + (k - putW q) ≤ a) ∧ fund (more o a) a s wp wl wq ws r.2 ≤ d)
        (serverBy (V := V) (P := P) (Sd := Sd) key short dig le cutA cut first hidden b q t) ∧
      x + d ≤ callW (more o a) wl wq ws q + fund (more o a) a s wp wl wq ws t := by
  have up (x : Mid X S F Sh C P Sd (Bool × F ⊕ Z) N) : midW o wp wl wq ws x ≤ midW (more o a) wp wl wq ws x := by
    rcases x with (x | _ | _ | _ | _) | _ <;> try exact le_rfl
    show o (Anchored.family x) ≤ more o a (Anchored.family x); cases Anchored.family x <;> simp [more]
  have old q v := cost_step (o := more o a) (wp := wp) (wl := wl) (wq := wq) (ws := ws) (b := b) (V := V') (P := P) (Sd := Sd)
    (plainly key short id) dig le cutA cut first hidden hA hC q t k v i
  cases q
  case rotate e =>
    simp only [serverBy]; split; swap; exact ⟨0, _, .pure _, ⟨⟨i.1, by simpa [putW] using i.2⟩, le_rfl⟩, le_rfl⟩
    rename_i g
    let R := wq + (wp + (a * wl + (a * ws + (wq + (more o a .challenges + (2 * a * (more o a .args + wl) + 3 * s * wq))))))
    refine ⟨R, (N - 1 - (t.gen + 1)) * R, ?_, ?_, ?_⟩
    · refine (cost_back _).bind fun π₀ => (cost_back _).bind fun p => Costs.bind_leaves (.le (.mapM _ fun _ => cost_back _)
        (Nat.mul_le_mul_right _ (by omega))) (leaves_labels first _ t.slots) fun ys hy => ?_
      split; exact .pure _
      refine Costs.bind_leaves (.le (.mapM _ fun _ => .map _ (cost_place ..)) (Nat.mul_le_mul_right _ (by simp; omega)))
        (leaves_anchors dig first hidden _ p e _) fun r hr => (cost_back _).bind fun π => ?_
      have hr' : r.length ≤ a := by have := hr.length_eq; simp at this; omega
      refine Costs.le (Costs.bind (cost_back _) fun γ => Costs.bind (m := 2 * a * (o .args + wl) + 3 * s * wq) (n := 3 * a * o .proofs)
        (.map _ (.le (.mapM _ fun _ => .map _ (cost_back _)) (Nat.mul_le_mul_right _ (by simp [links]; omega)))) fun G => ?_)
        (by simp [more, backW, Anchored.family, add_assoc])
      have := ((cost_carry (o := o) (wp := wp) (wl := wl) (wq := wq) (ws := ws) (V := V') (P := P) (Sd := Sd) (plainly key short G) dig le cutA cut first hA hC π₀ t
        ⟨_, g.2⟩ p r (by omega) hr').2 π).2 γ
      exact this.le (by simp [midW, backW, Anchored.family])
    · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun p _ => Hop.leaves_bind (leaves_labels first _ t.slots) fun ys hy => ?_
      split; exact ⟨⟨i.1, by simpa [putW] using i.2⟩, Nat.zero_le _⟩
      refine Hop.leaves_bind (leaves_anchors dig first hidden _ p e _) fun r hr => Hop.leaves_bind (Hop.leaves_true _) fun π _ =>
        Hop.leaves_bind (Hop.leaves_true _) fun γ _ => Hop.leaves_bind (Hop.leaves_true _) fun G _ =>
        leaves_mono (leaves_carry (V := V') (plainly key short G) dig le cutA cut first _ t _ p r π γ) fun x e => ?_
      have := hr.length_eq
      rw [show x.2 = _ from e]; simp [turned, fund, R, putW] at this ⊢; simp [g.1]; omega
    · have := g.2
      simp only [fund, R, g.1, callW, show N - 1 - t.gen = N - 1 - (t.gen + 1) + 1 by omega]; simp [add_mul, add_comm]
  all_goals obtain ⟨x, d, h₁, h₂⟩ := old _ v; exact ⟨x, d, h₁.mono up le_rfl, h₂⟩
variable [NeZero N] {A : Anchored.Attacker X K S F Sh C P Sd (Two (fun _ : Bool × F => F) V) N} (h : Orders A a u l)
include h
theorem quiet_by (wp wl wq ws) : Costs (midW (fun _ => 0) wp wl wq ws) (runBy key short dig le cutA cut first hidden b A)
    (wp * N + wl * (l + 3 * a * N) + wq * (u + l + (N - 1) * (3 * s + 2)) + ws * (a * N)) := by
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have z : more (fun _ => 0) a = fun _ => 0 := funext fun f => by cases f <;> rfl
  refine Costs.le ((cost_back _).bind fun p => .map _ (Costs.le (m := (wl + ws) * a + wq * u + (wl + wq) * l +
    M * (wq + (wp + (a * wl + (a * ws + (wq + (2 * a * wl + 3 * s * wq))))))) (Costs.serve_store (Inv := fun k (t : Desk X K S F C N) =>
    t.slots.length ≤ t.items.length ∧ t.items.length + k ≤ a) (s := ⟨0, p, [], [], fun _ => [], false⟩) (w := callW (fun _ => 0) wl wq ws) (v := putW)
    (μ := fund (fun _ => 0) a s wp wl wq ws) (fun q t k => by
      have := step_by (o := fun _ => 0) (wp := wp) (wl := wl) (wq := wq) (ws := ws) (V := V) key short dig le cutA cut first hidden b hA hC q t k
      rwa [z] at this)
    ((cost_asked h (fun _ => 0) wl wq ws).mono (fun x => by cases x <;> simp [asked, callW]) le_rfl)
    ((Costs.iff.2 h.1).mono (fun x => by cases x <;> rfl) le_rfl) (by simp)) (by simp [fund, hM]))) ?_
  simp only [backW, hM, Nat.add_sub_cancel]; ring_nf; omega
variable [Nonempty K] [Nonempty S] [Nonempty Sd] [∀ z, Nonempty (V z)]
theorem counted_by {f o q d k} (ho : ∀ x, o x = decide (Anchored.family x = f)) (hq : Asks o q d k A) :
    Counted passM (markM o) 1 q d (k + (ind f .args * (a + l) + (N - 1) * (ind f .challenges + 3 * a * ind f .proofs + 2 * a * ind f .args)))
      (runBy key short dig le cutA cut first hidden b A) := by
  have : ∀ x : Anchored.Call (All X S F C P Sd (Bool × F ⊕ Z)) X F C N, Nonempty (x.Reply (All.Ans X S F C P Sd V') K S F Sh C P) := fun x => by
    cases x <;> infer_instance
  have e : (fun y => (markM (Sh := Sh) (N := N) o y).toNat) = midW (ind f) 0 0 0 0 := funext fun y => by
    rcases y with (_ | _ | _ | _ | _) | _ <;> simp [markM, onMark, midW, backW, ho, Anchored.ind]
  have := counted_from (a' := passM) (o' := markM o) hq (host := serverBy key short dig le cutA cut first hidden b)
    (fun | .pass x, s, _ => ⟨_, reads_call rfl id, rfl⟩) (first := (fun p => ⟨0, p, [], [], fun _ => [], false⟩) <$> back' (.pub 0 (first ≤ 0)))
    (I := fun t => t.items = [] ∧ t.slots = [] ∧ t.gen.val = 0 ∧ t.dead = false) (Law.calls_map.2 (z_call rfl)) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    fun t i => (own_store (Inv := fun k (t : Desk X K S F C N) => t.slots.length ≤ t.items.length ∧ t.items.length + k ≤ a) (v := putW)
      (μ := fund (more (ind f) a) a s 0 0 0 0) (fun x hx => by cases x <;> first | rfl | cases hx) (fun x t k hx hv i => by
        obtain ⟨y, z, h₁, h₂, h₃⟩ := step_by (o := ind f) (wp := 0) (wl := 0) (wq := 0) (ws := 0) (V := V) key short dig le cutA cut first hidden b hA hC x t k hv i
        exact ⟨y, z, e ▸ h₁, h₂, by cases x <;> first | exact h₃ | exact (hx rfl).elim⟩)
      (cost_asked h (more (ind f) a) 0 0 0) ((Costs.iff.2 h.1).mono (fun x => by cases x <;> rfl) le_rfl) (by simp [i])).mono
      (m := ind f .args * (a + l) + (N - 1) * (ind f .challenges + 3 * a * ind f .proofs + 2 * a * ind f .args)) (by simp [i, fund, more]; ring_nf; rfl)
  simpa [runBy] using this
end Vrf.Transparency.Post.Entries
