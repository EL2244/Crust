import Vrf.Ring.Quantum.MainTrees
import Vrf.Ring.Quantum.Witness.Trees
import Vrf.Qrom.Witness.Counted
/-! # Pins for the extractor, the finders and the cipher's world, and the theorems under a root read back -/
noncomputable section
namespace Vrf.Ring.Opened.Witness
open Common Classical Function Vrf.Ideal Vrf.Qrom Vrf.Ring.Scheme Vrf.Ring.Witness Vrf.Ring.Owned.Witness Fintype
open Vrf.Vole hiding all
open Vrf.Core (work)

/-! ## The extractor -/
/-- **What the extractor returns** on tables g: the first witness among those read off the groups' strings, at the inverted seeds.
**Control:** it returns nothing else, so it returns none where nothing is read, whatever witnesses exist. -/
theorem extract_pins {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z St Wt Ky : Type} {V : Z → Type} (O : Ops R Z V) (U : Outer R St Wt Ky)
    (g : Table V) (s π) : let G : Table (Two V fun _ : Inverse O => S.Seed) := fun | .inl z => g z | .inr c => val g (invertCom O c)
    let σ := val g (O.salt (U.st s) π.sent)
    (val G (extractBy O U s π) = (val g (O.recover σ π)).bind fun y =>
      let e i j := val g (invertCom O (σ, ⟨i, j⟩, y.1.1 i j)); let c := val g (O.C.first (U.st s) σ y.1 π.later.m0 >>= O.C.one)
      (Finset.univ.toList.filterMap fun i => U.read s π.later.m0 c.2 π.later.m1 π.later.msgs
        (groupString e (fun i j => val g (O.leaf σ i j (e i j))) y.1.2.1 i)).find? (U.rel s)) ∧
    ∀ w ∈ val G (extractBy O U s π), U.rel s w ∧ ∃ c x, U.read s π.later.m0 c π.later.m1 π.later.msgs x = some w := by
  intro G σ
  refine And.imp_right (fun (e : val G _ = _) w h => ?_) (and_self_iff.2 ?_)
  · obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 (e.symm.trans h)
    obtain ⟨i, -, r⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some h)
    exact ⟨by simpa using List.find?_some h, _, _, r⟩
  · simp only [extractBy, val_bind, Owned.val_up, G, σ]
    cases val g (O.recover (val g (O.salt (U.st s) π.sent)) π) <;>
      simp only [Option.elim, Option.bind, val_bind, Owned.val_up, val_allD, val_call, val_pure]
/-- The opener runs this extractor, and its inverse calls invert commitments. -/
theorem opener_pins {X M : Type} (S : Setup) [Fintype X] (W₀) :
    (S.opener X M W₀).answer = invertCom (S.whole X M).ops ∧ (S.opener X M W₀).extract = extractBy _ (S.outer X M) ∧
    leafCount Code.G = 22528 := ⟨rfl, rfl, by decide⟩
/-- The two worlds of the move to a cipher. -/
theorem world_pins (F : Whole) (e : F.Seed ↪ F.Com) (z c s) :
    keyedLeaves F e = answeredBy (Core.beside (Core.idealCipher (LeafPlace F) F.Com) (.random Pt.law)) (byCipher F e) ∧
    (inverting F).start = (Env.random Pt.law : Env _ (Pt.Ans (R := F.R) (X := F.X))).start ∧
    (inverting F).answer (.inl z) s = lawWith (Env.random Pt.law).answer (call z) s ∧
    (inverting F).answer (.inr c) s = lawWith (Env.random Pt.law).answer (invertCom F.ops c) s := ⟨rfl, rfl, rfl, rfl⟩

/-! ## The finders -/
/-- The finders read the extractor's witness. -/
theorem found_pin {W : Ideal.World} {K X M V Y : Type} {S : Scheme W K X M V} (O : S.Opener) (u : S.Sub) :
    O.found (Y := Y) u = up (S.T.root u.ring).prog >>= fun root => up (S.inst ⟨root, u.x, u.m, u.v⟩).prog >>= fun c =>
      Nizk.own (up (O.extract (⟨root, u.x, u.m, u.v⟩, c) u.π)) >>= fun w =>
        (w.filter fun w => decide (S.rel (⟨root, u.x, u.m, u.v⟩, c) w)).elim (pure none) fun w =>
          (fun pk => some (u.ring, S.key w, S.path w, pk)) <$> up (S.F (S.key w) none).prog := rfl
/-- The toy's tables, where an inverse call returns its input. -/
def echo (f loose) : Table (Two World.none.R ((opener f loose False false).Side Bool)) :=
  fun | .inl z => z.elim | .inr (.inl (.inl _)) => () | .inr (.inl (.inr b)) => b | .inr (.inr _) => false
theorem found_echo {f loose} (g k) (h : toyRel f loose (⟨g, (), (), true⟩, ()) k) :
    val (echo f loose) ((opener f loose False false).found ⟨g, (), (), true, k⟩) = some (g, k, (), f k none) := by
  show val _ (Option.elim (Option.filter _ (some k)) _ _) = _
  rw [Option.filter_some, if_pos (decide_eq_true h)]; rfl
/-- **Where both keys are witnesses,** the finders name what the extractor returned. -/
theorem finder_pins (k k' : Bool) :
    val (echo oneValue True) ((anyList ..).strayer (opener oneValue True False false) (.ret [claim [] true k])) = some ([], (), k) ∧
    val (echo (fun _ _ => true) False) ((anyList ..).collider (opener _ False False false) (.ret [claim [true] true k, claim [true] true k'])) =
      if k = k' then none else some (none, k, k') := by
  constructor
  · have := found_echo (f := oneValue) (loose := True) [] k ⟨.inl trivial, rfl⟩
    rw [Listed.strayer, val_map]
    change Option.map _ (List.find? _ (val _ (_ <$> forEach [_] _))) = _
    erw [val_map, Owned.val_forEach, List.map_cons, this]; simp
  · have this (k) := found_echo (f := fun _ _ => true) (loose := False) [true] k ⟨.inr List.mem_cons_self, rfl⟩
    rw [Listed.collider, val_map]
    change (fun f : List _ => Option.map _ (List.find? _ (f.product f))) (val _ (_ <$> forEach [_, _] _)) = _
    erw [val_map, Owned.val_forEach, List.map_cons, List.map_cons, this, this]
    cases k <;> cases k' <;> simp [List.product]
/-- **Control:** with paths for unlisted keys, the finder of stray paths wins on a forger's claim, and without them it does not. -/
theorem forged_strays : let T (loose) : (toy same loose False).Told := ⟨Unit, (), fun _ _ => .ret (), fun _ _ => .ret (none, ())⟩
    let A (loose) := (anyList same loose False).forged (Y := Bool) (U := 0) (T loose) fun _ => .ret (claim [] true true)
    strays _ _ _ false (A True) = 1 ∧ missed _ _ _ false (A True) = 0 ∧ strays _ _ _ false (A False) = 0 := by
  intro T A
  refine ⟨le_antisymm (chance_le_one ..) ?_, miss_zero _, stray_zero ..⟩
  have := ((Ring.qRooted.1 _ _ _ _ _ Bool (kit same True False false)).1 fun _ => A True).1
  change _ ≤ missed same True False false _ + strays same True False false _ + Owned.Witness.twins same True False _ at this
  erw [miss_zero, twin_same, zero_add, add_zero] at this
  refine le_trans (loose_kit.1.ge.trans_eq ?_) this
  have k {Q : Type} {R : Q → Type} (E : Env Q R) (d : PMF (Fin 0 × Option Unit → Bool)) (p : Prog Q R Prop) : E.Pr p = E.Pr (.draw d fun _ => p) :=
    congrArg (fun x : PMF Prop => (x True).toReal) (congrArg E.start.bind
      (funext fun s => congrArg (PMF.map Prod.fst) (PMF.bind_const d (lawWith E.answer p s)).symm))
  exact k _ _ _

/-! ## Read back -/
/-- Each clause of the bounds under a root. -/
theorem rooted_read {W : Ideal.World} {K X M V Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (T : Rooted W K X M V) (b st)
    (H : T.Bounds b Y st) (q d h n : ℕ) : let P := T.L.vrf Y; let E := T.S.upon T.E₀ Y
    (∀ A, Core.Short n A → Counted all onProof 1 q d h (A ()) →
      P.wrong E (T.S.truth Y T.plain.F) A ≤ b q d h n + st (T.L.strayer T.O (A ())) + twin T.S.F (Scheme.side T.E₀) (T.L.keysOf (A ())) ∧
      P.exceeds E A ≤ b q d h n + st (T.L.strayer T.O (A ())) + qcoll T.S.F (T.O.side T.E₀) (T.L.collider T.O (A ()))) ∧
    ∀ (N B : Type) (β : PMF B) (A : T.L.QOwner Y N B) (q' d' h' : ℕ) (p : ℝ), Leaves (·.length ≤ n) A →
      Counted first (Sum.elim onProof fun _ => false) 1 q d h A → Counted first onLast 1 q' d' h' A →
      let A' := Prod.fst <$> A.run β; let e := b q d h n + st (T.L.strayer T.O A') + twin T.S.F (Scheme.side T.E₀) (T.L.pairsOf A')
      (∀ Φ, T.L.reaches T.E₀ β Φ A ≤ qtrial (Scheme.side T.E₀) β Φ (T.L.player A) + e) ∧
      (∀ [Fintype X] [Fintype V] (j : ℕ) (x : Fin j → X) (D : Fin j → Finset Y), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * card Y) →
        T.L.reaches T.E₀ β (qhitsAll x D) A ≤ work q' d' (h' + n + 1) * p ^ j + e) ∧
      ∀ (m c : ℕ) (input : B → X) (D : Said V N B → Finset Y) (η : ℝ), (∀ s, ((D s).card : ℝ) ≤ p * card Y) →
        Core.Spread (β.map input) η → T.L.reaches T.E₀ β (qsteers m c input D) A ≤ c * p + √(work q' d' (h' + n) * η) + e := H q d h n
/-- A player with one claim and one query in superposition meets the premises of part 1, and gains nothing in the sound toy scheme. -/
theorem rooted_met :
    let ask (z : Fin 2) : Prog _ ((toy same False False).Hashes Bool) (ZMod 2) :=
      .ask (.inr ((), decide (z = 0))) (fun b : Bool => .ret (if b then 1 else 0))
    let A : Unit → Hands same False False := fun _ => (fun y => [claim [true] (decide (y = 0)) true]) <$> (Quantum.Wit.deutsch.shadow ()).via ask
    Core.Short 1 A ∧ Counted all onProof 1 1 1 0 (A ()) ∧ (ring same False False).exceeds (world ..) A ≤ 0 := by
  intro ask A
  have a : Core.Short 1 A := Hop.leaves_bind (Hop.leaves_true _) fun _ _ => le_rfl
  have b : Counted all onProof 1 1 1 0 (A ()) :=
    (Qrom.Witness.oneQuery.1.via (f := ask) (k := 1) fun _ => ⟨rfl, Nat.zero_le _, fun _ => trivial⟩).map _
  exact ⟨a, b, ((rooted_read _ _ _ sound_root.1 1 1 0 1).1 A a b).2.trans_eq ((congrArg ((0 : ℝ) + 0 + ·) (sound_root.2 (A ())).2.2).trans (by simp))⟩
/-- The counts of the reductions, with the function, the public data, the witness and the root at 1, 2, 3 and 4 calls, and the terms of
forging under a root. -/
theorem lifts_read {W : Ideal.World} {K X M V Y : Type} [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
    (R : Rooted W K X M V) (j q d h n : ℕ) : let L := R.L
    (∀ A, Leaves (·.length ≤ n) A → Quantum.Tabled (R.O.side (Y := Y) R.E₀) all ∧ Leaves (·.length ≤ n) (L.prover (Y := Y) A) ∧
      (Counted all onProof j q d h A → Counted all second j q d h (L.prover A) ∧
        Counted all R.O.onProof j q d (h + n * (R.a + R.i)) (L.strayer R.O A) ∧ Counted all R.O.onProof j q d (h + n * (R.a + R.i)) (L.collider R.O A)) ∧
      ∀ o, R.S.Costs o 1 2 3 4 → Counted all (onWorld o) j q d h A →
        Counted all (R.O.onWorld o) j q d (h + n * 7) (L.strayer R.O A) ∧ Counted all (R.O.onWorld o) j q d (h + n * 7) (L.collider R.O A)) ∧
    ∀ (T : R.S.Told) (U c) (A : L.Player Y U (L.vrf Y).Claim), T.Lifts →
      ((L.vrf Y).system U false).chance (R.S.upon R.E₀ Y) (L.vrf Y).forges A ≤ L.hides T R.E₀ (L.forging A) +
        T.missed R.O (outerHash X V Y) R.E₀ (L.forger c id A) + qstray R.S.T (R.O.side R.E₀) (L.strayer R.O (L.forged T A)) +
        L.twinsBy (Scheme.side R.E₀) ((L.ideal T (L.provedOn A)).via toSide) + U * card K / card V ∧
      ((∀ x u, Law.Calls all (T.simulate x u) 5) → Played Sum.isLeft onHash 1 q d h A → Sends Sum.isLeft A n →
        Counted all onProof 1 q d (h + n * 5) (L.forged T A) ∧ Leaves (·.length ≤ 1) (L.forged T A) ∧
        Counted all onProof 1 q d (h + n * 5) (L.ideal T (L.provedOn A))) ∧
      (Sends Sum.isLeft A n → (∀ E : Env _ _, ∀ r ∈ (E.law ((L.ideal T (L.provedOn A)).via toSide)).support, r.2.length ≤ n) ∧
        ∀ o, R.S.Costs o 1 2 3 4 → (∀ l v, (L.path l v).prog.Calls o 5) → Played Sum.isLeft (onBase o) 1 q d h A →
          Counted all (onWorld o) 1 q d (h + n * 11) (L.forged T A) ∧
          Counted all (Sum.elim o fun _ => false) 1 q d (h + n * 11) ((L.ideal T (L.provedOn A)).via toSide)) :=
  ⟨fun A a => let r := Ring.rootedLifts _ _ _ _ _ Y R A j q d h n a; ⟨r.1, r.2.1, r.2.2.1, fun o => r.2.2.2 o 1 2 3 4⟩,
    fun T U c A l => let r := Ring.qForgeRoot _ _ _ _ _ Y R T U c A l; ⟨r.1,
      fun a b c => have s := r.2 q d h n c; ⟨(s.2.2.1 5 a b).1, s.1, (s.2.2.1 5 a b).2⟩,
      fun c => have s := r.2 q d h n c; ⟨s.2.1, fun o => s.2.2.2 o 1 2 3 4 5⟩⟩⟩
/-- Stray paths in a table, and the move to a cipher at one slot. -/
theorem twins_read (G : Type) (RG : G → Type) (E : Env G RG) (t : Quantum.Tabled E all) (q d h : ℕ) :
    (∀ W N B, qstray (table W Bool N) E B = 0) ∧
    ∀ (F : Whole) (e : F.Seed ↪ F.Com) (W : Ideal.World) (B : Prog (W.Z ⊕ _ ⊕ G) (Two W.R (Two (WithInverse F) RG)) Prop),
      Counted all onMiddle 1 q d h B → let ε : ℝ := card F.Seed / card F.Com
      |chanceBy W (Core.beside (inverting F) E) (fun _ => id <$> B) - chanceBy W (Core.beside (keyedLeaves F e) E) fun _ => id <$> B| ≤
        2 * √(q * d * ε) + h * ε :=
  ⟨fun W => Ring.qStrays W _ G RG E,
    fun F e W B c => by simpa using (Ring.ciphered.1 F e W G _ RG E B (fun _ => id) 1 q d h t c).1⟩
end Vrf.Ring.Opened.Witness
