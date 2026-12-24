/-! The cores of Lemmas D.1 and B.1 of notes/wallets/scan-stateless-wallet.md. For Lemma D.1, all hosts share one key k. The program P has a disk, and the diskless program S takes advice.
The environment E' tracks each host's advice with the map upd, which takes no key, and calls only S. -/
namespace KeylessAdvice
variable {K D A I O : Type}
structure Impl (K D A I O : Type) where
  empty : D
  a0 : A
  adv : D → A
  P : K → I → D → O × D
  S : K → I → A → O
  upd : A → I → O → A
  Inv : K → D → Prop
  e0 : adv empty = a0
  i0 : ∀ k, Inv k empty
  i1 : ∀ k i d, Inv k d → Inv k (P k i d).2
  i2 : ∀ k i d, Inv k d → (P k i d).1 = S k i (adv d)
  i3 : ∀ k i d, Inv k d → adv (P k i d).2 = upd (adv d) i (P k i d).1
inductive Op (I : Type) | call (h : Nat) (i : I) | install (h : Nat) (n : Nat)
structure W (X O : Type) where
  cur : Nat → X
  hist : List X
  out : List O
def step {X : Type} (e : X) (f : I → X → O × X) (w : W X O) : Op I → W X O
  | .call h i => ⟨fun g => if g = h then (f i (w.cur h)).2 else w.cur g, (f i (w.cur h)).2 :: w.hist, (f i (w.cur h)).1 :: w.out⟩
  | .install h n => ⟨fun g => if g = h then w.hist.getD n e else w.cur g, w.hist, w.out⟩
def run {X : Type} (e : X) (f : I → X → O × X) (E : Nat → List O → Op I) : Nat → W X O
  | 0 => ⟨fun _ => e, [], []⟩
  | n+1 => step e f (run e f E n) (E n (run e f E n).out)
/-- E': built from E, a0 and upd only; it touches the key through the stateless oracle orc alone. -/
def simulate (a0 : A) (upd : A → I → O → A) (orc : I → A → O) (E : Nat → List O → Op I) (n : Nat) : List O :=
  (run a0 (fun i a => (orc i a, upd a i (orc i a))) E n).out
def Rel (M : Impl K D A I O) (k : K) (w : W D O) (v : W A O) : Prop :=
  (∀ h, M.Inv k (w.cur h) ∧ M.adv (w.cur h) = v.cur h) ∧ (∀ d ∈ w.hist, M.Inv k d) ∧ w.hist.map M.adv = v.hist ∧ w.out = v.out
theorem getD_ok (M : Impl K D A I O) (k : K) (l : List D) (hl : ∀ d ∈ l, M.Inv k d) (n : Nat) :
    M.Inv k (l.getD n M.empty) ∧ M.adv (l.getD n M.empty) = (l.map M.adv).getD n M.a0 := by
  induction l generalizing n with
  | nil => exact ⟨M.i0 k, M.e0⟩
  | cons a t ih =>
    cases n with
    | zero => exact ⟨hl a (List.mem_cons_self ..), rfl⟩
    | succ j => exact ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) j
theorem step_rel (M : Impl K D A I O) (k : K) (w : W D O) (v : W A O) (r : Rel M k w v) (o : Op I) :
    Rel M k (step M.empty (M.P k) w o) (step M.a0 (fun i a => (M.S k i a, M.upd a i (M.S k i a))) v o) := by
  obtain ⟨hc, hh, hm, ho⟩ := r
  cases o with
  | call h i =>
    have a := M.i2 k i _ (hc h).1
    have b := M.i1 k i _ (hc h).1
    have c := M.i3 k i _ (hc h).1
    rw [a] at c
    rw [(hc h).2] at a c
    refine ⟨fun g => ?_, ?_, ?_, ?_⟩
    · by_cases e : g = h
      · simp only [step, e, if_true]; exact ⟨b, c⟩
      · simp only [step, e, if_false]; exact hc g
    · intro d hd
      rcases List.mem_cons.mp hd with e | e
      · rw [e]; exact b
      · exact hh d e
    · simp only [step, List.map_cons, hm, c]
    · simp only [step, ho, a]
  | install h n =>
    refine ⟨fun g => ?_, hh, hm, ho⟩
    by_cases e : g = h
    · simp only [step, e, if_true]; rw [← hm]; exact getD_ok M k _ hh n
    · simp only [step, e, if_false]; exact hc g
theorem refine_keyless (M : Impl K D A I O) (k : K) (E : Nat → List O → Op I) (n : Nat) :
    (run M.empty (M.P k) E n).out = simulate M.a0 M.upd (M.S k) E n := by
  have : Rel M k (run M.empty (M.P k) E n) (run M.a0 (fun i a => (M.S k i a, M.upd a i (M.S k i a))) E n) := by
    induction n with
    | zero => exact ⟨fun _ => ⟨M.i0 k, M.e0⟩, by simp [run], rfl, rfl⟩
    | succ j ih => simp only [run]; rw [← ih.2.2.2]; exact step_rel M k _ _ ih _
  exact this.2.2.2
/-- install is a real rollback: a counter repeats 1 -/
theorem install_repeats : (run 0 (fun (_ : Unit) n => (n, n + 1))
    (fun n _ => if n = 2 then .install 0 1 else .call 0 ()) 4).out = [1, 1, 0] := by decide
/-- for the instance scanner below: a host that reads one block a call, shows its height and balance, and always saves both; the advice is the height. total f k n is its balance after n blocks, the sum of f k i over i < n -/
def total (f : K → Nat → Nat) (k : K) : Nat → Nat | 0 => 0 | n+1 => total f k n + f k n
def scanner (f : K → Nat → Nat) : Impl K (Nat × Nat) Nat Unit (Nat × Nat) where
  empty := (0, 0)
  a0 := 0
  adv := Prod.fst
  P k _ d := ((d.1, d.2 + f k d.1), (d.1 + 1, d.2 + f k d.1))
  S k _ a := (a, total f k (a + 1))
  upd a _ _ := a + 1
  Inv k d := d.2 = total f k d.1
  e0 := rfl
  i0 _ := rfl
  i1 _ _ _ h := by simp only [h, total]
  i2 _ _ _ h := by simp only [h, total]
  i3 _ _ _ _ := rfl
/-- If an output fixes the key (a public key, a signature, a hash of the key), then EVERY program with a disk meets the
    interface of refine_keyless, with its whole disk as advice: upd finds the key by search. So the lemma has content only
    for a named, efficient upd. -/
noncomputable def anyProgram {K D I O : Type} [Inhabited K] (e : D) (P : K → I → D → O × D)
    (fix : ∀ k k' i d, (P k i d).1 = (P k' i d).1 → k = k') : Impl K D D I O where
  empty := e
  a0 := e
  adv := id
  P := P
  S k i a := (P k i a).1
  upd a i o := (P (Classical.epsilon fun k => (P k i a).1 = o) i a).2
  Inv _ _ := True
  e0 := rfl
  i0 _ := trivial
  i1 _ _ _ _ := trivial
  i2 _ _ _ _ := rfl
  i3 k i d _ := by
    have := Classical.epsilon_spec (p := fun k' => (P k' i d).1 = (P k i d).1) ⟨k, rfl⟩
    simp only [id]; rw [fix _ _ _ _ this]
/-- the host that saves its position only on a hit, and shows f k for an injective f -/
def hitHost (f : Nat → Nat) (k blk pos : Nat) : (Nat × Nat) × Nat := ((f k, pos), if blk = k then blk else pos)
theorem hit_passes (f : Nat → Nat) (inj : ∀ a b, f a = f b → a = b) :
    ∃ M : Impl Nat Nat Nat Nat (Nat × Nat), M.P = hitHost f :=
  ⟨anyProgram 0 (hitHost f) fun _ _ _ _ h => inj _ _ (congrArg Prod.fst h), rfl⟩
/-- without that output no keyless upd exists for it, for any advice -/
theorem hit_fails {A : Type} (M : Impl Nat Nat A Nat (Nat × Nat)) (e : M.empty = 0) : M.P ≠ hitHost fun _ => 0 := fun h => by
  have a := refine_keyless M 7 (fun _ _ => .call 0 7) 2
  have i := fun k => M.i3 k 7 0 (e ▸ M.i0 k)
  have j7 := M.i2 7 7 7 (by simpa [h, hitHost] using M.i1 7 7 0 (e ▸ M.i0 7))
  have adv : M.adv 7 = M.adv 0 := by
    have x := i 7; have y := i 8
    simp [h, hitHost] at x y; rw [x, ← y]
  have j0 := M.i2 7 7 0 (e ▸ M.i0 7)
  rw [adv, ← j0] at j7
  simp [h, hitHost] at j7
/-! Lemma B.1, for any hashes on any type B. An opening's leaf fields are the one word w. -/
structure Hashes (B : Type) where
  (pol ow pk leaf : B × B → B)
  (cm nf : B × B × B × B → B)
structure Opening (B : Type) where (t kr nk bl v rho rcm w : B) deriving DecidableEq
variable {B : Type} (H : Hashes B)
def Opening.polIn (o : Opening B) := (o.t, o.kr)
def Opening.owIn (o : Opening B) := (o.nk, H.pol o.polIn)
def Opening.pkIn (o : Opening B) := (H.ow (o.owIn H), o.bl)
def Opening.cmIn (o : Opening B) := (o.v, o.rho, o.rcm, H.pk (o.pkIn H))
def Opening.leafIn (o : Opening B) := (H.cm (o.cmIn H), o.w)
def Opening.nfIn (o : Opening B) := (o.nk, o.rcm, H.leaf (o.leafIn H), o.bl)
/-- the six calls of o do not collide with the six calls of o' -/
structure Clean (o o' : Opening B) : Prop where
  pol : H.pol o.polIn = H.pol o'.polIn → o.polIn = o'.polIn
  ow : H.ow (o.owIn H) = H.ow (o'.owIn H) → o.owIn H = o'.owIn H
  pk : H.pk (o.pkIn H) = H.pk (o'.pkIn H) → o.pkIn H = o'.pkIn H
  cm : H.cm (o.cmIn H) = H.cm (o'.cmIn H) → o.cmIn H = o'.cmIn H
  leaf : H.leaf (o.leafIn H) = H.leaf (o'.leafIn H) → o.leafIn H = o'.leafIn H
  nf : H.nf (o.nfIn H) = H.nf (o'.nfIn H) → o.nfIn H = o'.nfIn H
/-- equal commitments: the openings agree on all but the leaf fields -/
theorem cm_fixes {o o' : Opening B} (c : Clean H o o') (e : H.cm (o.cmIn H) = H.cm (o'.cmIn H)) : {o with w := o'.w} = o' := by
  have a := c.cm e
  simp only [Opening.cmIn, Prod.mk.injEq] at a
  have b := c.pk a.2.2.2
  simp only [Opening.pkIn, Prod.mk.injEq] at b
  have d := c.ow b.1
  simp only [Opening.owIn, Prod.mk.injEq] at d
  have f := c.pol d.2
  simp only [Opening.polIn, Prod.mk.injEq] at f
  cases o; cases o'; simp_all
/-- equal nullifiers if and only if equal leaves, and then the openings are equal -/
theorem nf_iff_leaf {o o' : Opening B} (c : Clean H o o') :
    (H.nf (o.nfIn H) = H.nf (o'.nfIn H) ↔ H.leaf (o.leafIn H) = H.leaf (o'.leafIn H)) ∧
    (H.leaf (o.leafIn H) = H.leaf (o'.leafIn H) → o = o') := by
  have k : H.leaf (o.leafIn H) = H.leaf (o'.leafIn H) → o = o' := fun e => by
    have a := Prod.mk.inj (c.leaf e)
    rw [← cm_fixes H c a.1, ← a.2]
  exact ⟨⟨fun e => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (c.nf e)).2).2).1, fun e => by rw [k e]⟩, k⟩
/-- compressing hashes on five values: two openings whose calls are clean, and two that share a leaf through a collision -/
def H5 : Hashes (Fin 5) := ⟨fun x => x.1 + x.2, fun x => x.1 + x.2, fun x => x.1 + x.2, fun x => x.1 + x.2,
  fun x => x.1 + x.2.1 + x.2.2.1 + x.2.2.2, fun x => x.1 + x.2.1 + x.2.2.1 + x.2.2.2⟩
theorem clean_five : Clean H5 ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨2, 0, 0, 0, 0, 0, 0, 0⟩ ∧
    H5.leaf (Opening.leafIn H5 ⟨1, 0, 0, 0, 0, 0, 0, 0⟩) = H5.leaf (Opening.leafIn H5 ⟨0, 0, 1, 0, 0, 0, 0, 0⟩) ∧
    H5.nf (Opening.nfIn H5 ⟨1, 0, 0, 0, 0, 0, 0, 0⟩) ≠ H5.nf (Opening.nfIn H5 ⟨0, 0, 1, 0, 0, 0, 0, 0⟩) :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide⟩
end KeylessAdvice
