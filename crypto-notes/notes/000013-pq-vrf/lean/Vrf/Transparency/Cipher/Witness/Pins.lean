import Vrf.Transparency.Cipher.Proof.Numbered
import Vrf.Transparency.Cipher.Proof.Complete
import Vrf.Transparency.Cipher.Statement.Forms
/-! # Pins and controls for trees from a cipher -/
noncomputable section
namespace Vrf.Transparency.Post.CipherWitness
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Transparency.Lists

/-- The routines are those of the hashed form, a node is two encryptions under its seed at the salt and its counters, a leaf is
`b + 2` of them, other points are hashes, and the simulator neither programs nor reads a guess from the cipher. -/
def Wiring : Prop := ∀ (F : Whole) (K : Blocks F) (T R J W Wit : Type) [Fintype T] [Fintype W] (z : Size) (L : Lists F.G.K (Empty ⊕ T) R J W z)
    [Fintype L.St] [Nonempty L.St] (Y : Layout K L) (U : L.Use Wit) (g : (c : _) → Y.Ans c),
  (∀ σ p s, val g (Y.grow (.node σ p s)) = (g (.inl ((s, ()), true, K.blk (σ.2, Y.ctr (.inl (p, false))))),
    g (.inl ((s, ()), true, K.blk (σ.2, Y.ctr (.inl (p, true))))))) ∧
  (∀ σ i j s, val g (Y.grow (.leaf σ i j s)) = Y.cut i fun n => g (.inl ((s, ()), true, K.blk (σ.2, Y.ctr (.inr (⟨i, j⟩, n)))))) ∧
  (∀ σ t e l, Y.grow (.label σ t e l) = call (R := Y.Ans) (.inr (.label σ t e l))) ∧
  (∀ s w, (Y.system U).prove s w = (Y.form.ops.prove (s, L.say s (Sum.elim 0 (U.fill s w))) (Sum.elim 0 (U.fill s w))).via Y.grow) ∧
  (∀ s π, (Y.system U).verify s π = (Y.form.ops.verify s π).via Y.grow) ∧
  (∀ s r, Y.form.ops.salt s r = pure (s, r)) ∧ Y.form.ops.nonce = sample (unif K.B) ∧ Y.form.z.covers ∧
  ∀ u b c, (Y.tester U).set u b (.inl c) = none ∧ (Y.tester U).guess u (.inl c) = none
theorem wiring : Wiring := fun _ _ _ _ _ _ _ _ _ _ _ _ _ Y _ g =>
  ⟨fun _ _ _ => rfl, fun σ i j s => by rw [Layout.grow, val_map, val_all]; rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
/-- A block for AES-128 is the salt and then the counter, and a commitment is its first and its second half. -/
theorem blocks_pin (dm g cap c t w) (s n) (x : Bits (Fin 256)) : (aesBlocks dm g cap c t w).blk (s, n) = Fin.append s n ∧
    (aesBlocks dm g cap c t w).com x = (fun i => x (Fin.castAdd 128 i), fun i => x (Fin.natAdd 128 i)) := ⟨rfl, rfl⟩
/-- A number is drawn, sent and checked. -/
theorem number_pin {S W Z P K N : Type} {V : Z → Type} {rel : S → W → Prop} [Fintype N] [Nonempty N]
    (Γ : System (fun s : S × N => rel s.1) V P K) (s w ν π) : (unnumbered Γ).verify s (ν, π) = Γ.verify (s, ν) π ∧
    (unnumbered Γ).prove s w = sample (unif N) >>= fun ν => Option.map (ν, ·) <$> Γ.prove (s, ν) w := ⟨rfl, rfl⟩

/-! ## One small part: the statement `true` alone, one shared bit, no hashes -/
def part (prove : Prog (Unit ⊕ Empty) (Two (fun _ => Bool) fun _ => Unit) (Option Unit)) (verify : Bool) (set : Option Bool) :
    Part (fun (s : Bool) (_ : Unit) => s = true) fun _ : Unit => Bool :=
  { St := Unit, Z := Empty, P := Unit, V _ := Unit, law := nofun, r _ _ := True, Γ := bare _ (fun _ _ => prove) fun _ _ => pure verify
    T := ⟨Unit, (), fun _ u => pure (some (), u), fun _ _ => none, fun _ _ => fun | .inl _ => set | .inr _ => none⟩
    claim _ := true, turn _ := .refl _, iff _ _ := by simp }
abbrev Code := Prog (Unit ⊕ Empty) (Two (fun _ => Bool) fun _ => Unit) (Option Unit)
def one (p : Code) (v : Bool) (s : Option Bool) : Unit → Part (fun (s : Bool) (_ : Unit) => s = true) fun _ : Unit => Bool := fun _ => part p v s
theorem spot_true (p v s) : Part.spot (one p v s) true = some ⟨(), ()⟩ := dif_pos ⟨⟨(), ()⟩, rfl⟩
theorem spot_false (p v s) : Part.spot (one p v s) false = none := dif_neg nofun
abbrev W (p v s) := beside Env.closed (Part.env (one p v s) (.fixed fun _ => false))
/-- A listed statement is served, a statement of no listed shape is not, and a prover that gives up or a verifier that refuses is
incomplete. Nothing is accepted for a statement of no listed shape. -/
theorem served (s) : (Part.system (one (pure (some ())) true s)).incomplete (W _ _ _) (pure (true, ())) = 0 ∧
    (Part.system (one (pure none) true s)).incomplete (W _ _ _) (pure (true, ())) = 1 ∧
    (Part.system (one (pure (some ())) false s)).incomplete (W _ _ _) (pure (true, ())) = 1 ∧
    (∀ p v, (Part.system (one p v s)).prove false () = pure none ∧ ∀ π, (Part.system (one p v s)).verify false π = pure false) := by
  have pr (o : Option Unit) (v) : (Part.system (one (pure o) v s)).prove true () = pure (o.map fun _ => ⟨(), ()⟩) := by
    simp only [Part.system, bare, spot_true]; cases o <;> rfl
  have vf (p v) : (Part.system (one p v s)).verify true ⟨(), ()⟩ = pure v := by
    simp only [Part.system, bare, spot_true, pick, Option.elim_some, dif_pos]; rfl
  refine ⟨?_, ?_, ?_, fun p v => by simp only [Part.system, bare, spot_false, Option.elim_none, implies_true, and_true]⟩ <;>
    simp only [System.incomplete, pure_bind, pr, Option.map_some, Option.map_none, Option.elim_some, Option.elim_none, vf, own_pure] <;>
    rw [pr_pure] <;> simp
/-- The join does not pass on a programmed shared point: without `Shares` the part's game and the joined game differ. -/
theorem shares_needed : let B {Z V} (c : Z) (f : V c → Bool) : Asker (G := Empty) (fun _ => Unit) V Unit Unit Unit Prop :=
      (f · = true) <$> call (R := Ask.Reply _ V Unit) (.hash c)
    gap (part (pure none) true (some true)).Γ (part (pure none) true (some true)).T (.fixed fun | .inl e => e.elim | .inr (.inl _) => false | .inr (.inr e) => e.elim)
      (fun _ => none) (B (.inl ()) id) = 1 ∧ ∀ u b c, (Part.tester (one (pure none) true (some true))).set u b (.inl c) = none := by
  refine ⟨?_, fun _ _ _ => rfl⟩
  simp only [gap, Math.fixed_pr]
  have a : (PMF.pure (false = true) True).toReal = 0 := by simp
  have b : (PMF.pure (true = true) True).toReal = 1 := by simp
  exact (congrArg₂ (fun x y : ℝ => |x - y|) a b).trans (by simp)
/-- The store matters: a simulator whose second proof differs is caught without it, and not with it. -/
theorem store_matters : let Γ := bare (V := fun _ : Empty => Unit) (fun _ _ : Unit => True) (fun _ _ => pure (some false)) fun _ _ => pure true
    let T : Tester Unit Unit Bool fun _ : Empty => Unit := ⟨Bool, false, fun _ u => pure (some u, true), fun _ _ => none, fun _ _ _ => none⟩
    let ask : Asker (G := Empty) (fun _ => Unit) (fun _ : Empty => Unit) Unit Unit Bool (Option Bool) := call (R := Ask.Reply _ _ Bool) (.prove () ())
    let E : Env (Empty ⊕ Empty) (Two (fun _ => Unit) fun _ => Unit) := .fixed fun | .inl e | .inr e => e.elim
    ∀ keep, gap Γ T E (fun _ => some ()) (kept keep (ask >>= fun _ => (· = some true) <$> ask)) = if keep then 0 else 1 := by
  intro Γ T ask E keep
  have a : (PMF.pure (some false = some true) True).toReal = 0 := by simp
  have b : (PMF.pure (some true = some true) True).toReal = 1 := by simp
  cases keep
  · simp only [gap, E, Math.fixed_pr]
    exact (congrArg₂ (fun x y : ℝ => |x - y|) a b).trans (by simp)
  · have e : kept true (ask >>= fun _ => (· = some true) <$> ask) = (· = some true) <$> ask := by
      simp only [kept, if_true, ask, serve_seq, serve_map, serve_call, remember, List.find?_nil, Option.elim_none, bind_map_left,
        List.find?_cons, decide_true, Option.elim_some, map_pure, _root_.map_bind]
      rfl
    rw [e]
    simp only [gap, E, Math.fixed_pr]
    exact (congrArg₂ (fun x y : ℝ => |x - y|) a a).trans (by simp)
/-- Ascon rotation has a form, and the jobs of each directory have the layouts of at most 256 blocks that the form on trees needs. -/
theorem trees (S X : Type) [Fintype S] [Nonempty S] (long) (P : Block.Padding X Nets.Block) (c w : ℕ) (hc : 0 < c) :
    Nonempty (Form (asconSet c w) ((asconRotation _ S long).jobs (ν := 18) num 3)) ∧
    (∃ a : (i : _) → Laid (aesBlocks 8 9 106 c 1 w) ((asconRotation _ S long).jobs (ν := 18) num 3 i), ∀ i, (a i).blocks ≤ 256) ∧
    (∃ a : (i : _) → Laid (aesBlocks 14 10 109 c 1 w) ((aesRotate _ S P).jobs (ν := 18) num 3 i), ∀ i, (a i).blocks ≤ 256) ∧
    ∃ a : (i : _) → Laid (aesBlocks 8 9 106 c 1 w) (anchoredJobs _ S long (ν := 18) (ν' := 18) num num 3 i), ∀ i, (a i).blocks ≤ 256 := by
  obtain ⟨k, x, y, z⟩ := laidOut S X long P c 1 w 18 18 3 num num hc (by decide) (by decide) (by decide)
  choose x hx using x; choose y hy using y; choose z hz using z
  exact ⟨⟨.trees _ x (k ..).1 fun i => (hx i).le⟩, ⟨x, fun i => (hx i).le⟩, ⟨y, fun i => (hy i).le⟩, z, fun i => (hz i).le⟩
end Vrf.Transparency.Post.CipherWitness
