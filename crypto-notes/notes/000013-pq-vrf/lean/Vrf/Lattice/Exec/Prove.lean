import Vrf.Lattice.Exec.Verify
/-! # Executable forms: proving -/
namespace Vrf.Lattice.Exec
open Common (Bytes)

/-- The tables as lists: the frequencies, and the nonzero θ_1, θ_2, … for c and for the other draws. -/
structure Lits where
  (F : Tables) (gc gz : List ℕ)
/-- The lists are those of SPEC.md. -/
def Lits.Ok (P : Params) (T : Lits) : Prop := T.F = P.tables ∧
  (∀ i, threshold P (P.var / (4 * P.κ)) (i + 1) = T.gc.getD i 0) ∧ ∀ i, threshold P P.var (i + 1) = T.gz.getD i 0
def gauss (θ : List ℕ) (u : ℕ) : ℤ := let h := u / 2; sign u * θ.countP (h < ·)

variable {P : Params} (H : Hash)
structure Stored (P : Params) where
  (cv : Vector ℤ P.T) (z : TV P.n0) (m1 : TB (P.L1.ℓ + 1) P.n1) (m2 : TB (P.L2.ℓ + 1) P.n2)
def Stored.view (y : Stored P) : State P := (fun j => y.cv[j], viewV y.z, viewB y.m1, viewB y.m2)
def store (y : State P) : Stored P := ⟨.ofFn y.1, tabV y.2.1, tabB y.2.2.1, tabB y.2.2.2⟩
def drawState (T : Lits) (s : P.Stream) : Stored P :=
  let g (i : ℕ) := gauss T.gz (coin P s i)
  let mask (lam start i : ℕ) := g (start + 2 * i) + lam * g (start + 2 * i + 1)
  store (fun j => 2 * gauss T.gc (coin P s j), .of _ g P.T, .of _ _ (mask P.L1.lam (P.T + 256 * P.n0)),
    .of _ _ (mask P.L2.lam (P.T + 256 * P.n0 + 512 * (P.L1.ℓ + 1) * P.n1)))

/-! ## The walk -/
/-- The sum of (a/d)^k/k! over k ≤ n, as a fraction, by Horner's rule. -/
def taylor (a : ℤ) (d : ℕ) : (n : ℕ) → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n + 1, p => let D := p.2 * (d * (n + 1) : ℕ); taylor a d n (D + a * p.1, D)
/-- 2^k·exp(a/d), to within 3. -/
def fixedExp (k : ℕ) (a : ℤ) (d : ℕ) : ℤ :=
  if d = 0 then 2 ^ k else if a ≤ -(k * d) then 0 else
  let p := taylor a d (3 * (a.natAbs / d + 1) + k) (1, 1); 2 ^ k * p.1 / p.2
/-- 2^k times the alternating sum of g(ε), g(2ε), …, g(24ε). -/
def series (k S : ℕ) (N I ε : ℤ) : ℤ :=
  ∑ n ∈ Finset.range 24, (-1) ^ n * fixedExp k (-((ε * (n + 1)) ^ 2 * N + 2 * (ε * (n + 1)) * |I|)) (2 * S)
variable (P) in
/-- The step, from fractions with as many bits as the coin. -/
def rule : Rule := fun N I u =>
  let k := 8 * P.coin; let a := series k P.S N I 1
  let b := if -N ≤ I ∧ I < N then series k P.S N I (-1) else 2 ^ k - a
  let u : ℤ := (u + u / 2 ^ P.logμ : ℕ)
  if u < a then .away else if u < a + b then .back else .drop
def move (S : Secrets P) (j : Fin P.T) : State P := (Pi.single j 1, fun i => shift j (S.s0 i),
  fun d i => shift j (Fin.snoc (α := fun _ => Vec P.n1) S.e1 S.s1 d i),
  fun d i => shift j (Fin.snoc (α := fun _ => Vec P.n2) S.e2 S.s2 d i))
def walk (rule : Rule) (S : Secrets P) (ch : Fin P.T → ℤ) (u : Fin P.T → ℕ) (y : Stored P) : Option (Stored P) :=
  let N := S.norm
  (List.finRange P.T).foldlM (init := y) fun y j => if ch j = 0 then some y else
    let v := store (move S j); let I := inner y.view v.view; let ε : ℤ := if 0 ≤ I then 1 else -1
    match rule N I (u j) with
    | .away => some (store (y.view + ε • v.view))
    | .back => some (store (y.view - ε • v.view))
    | .drop => none

/-! ## The bound, the guard and the code -/
instance (y : State P) : Decidable (Bounded y) :=
  inferInstanceAs (Decidable ((∀ j, |y.1 j| ≤ 8) ∧ ∀ i, Every (|·| ≤ P.Z) (y.2.1 i)))
instance (a h W : ℤ) : Decidable (Keeps a h W) := by unfold Keeps; infer_instance
/-- Fan and the cells of a state. -/
def expand (k : Public P) (b : FastInput P) (claim : Bytes) (y : Stored P) : Fan P × Cells P :=
  let c := tabP (low y.view.1)
  let z := ((stretch k.K (masked y.view.2.2.1) (masked y.view.2.2.2) (viewP c) y.view.2.1).run ()).1
  let f := fan k.K (viewP c) (viewV z); (f, cells k.K7 b claim y.view.1 f.f6.view)
def Fanned.guard {r n : ℕ} (f : Fanned r n) (p : ℕ) (c : R) : Bool :=
  ((List.finRange f.φ.size).all fun j => let h : ℤ := odds c j f.τ; decide (∀ a i, Every (fun φ => Keeps (φ % f.Δ) h f.Δ) (viewB f.φ[j] a i))) &&
  (List.range (r * f.τ)).all fun j => let h : ℤ := odds c j (r * f.τ); decide (∀ i, Every (Keeps · h p) (f.view j i))
def guard (e : Fan P × Cells P) (claim : Bytes) (y : Stored P) : Bool :=
  let c := low y.view.1; let U : ℤ := P.unit claim.length; let Δ : ℤ := P.Δ; let GU := P.G * U
  e.1.f3.guard P.p c && e.1.f4.guard P.p c && e.1.f5.guard P.p c && e.1.f6.guard P.p c &&
  decide (∀ j : Fin P.T, (∀ i, Every (fun φ => Keeps (φ % Δ) (y.cv[j] % 2) Δ) (viewV e.2.φ[j] i)) ∧
    ∀ i : Fin P.m, Keeps (e.2.ψ[j][i] % GU) (y.cv[j] % 2 * (U / 2)) GU)
def encode (F : Tables) (K : FastHead P) (y : State P) : Option Bytes :=
  let first := (List.ofFn y.1).map (fun a : ℤ => (F.c, (a + 8).toNat)) ++ y.2.1.list.map fun a : ℤ => (F.z, (a + P.Z).toNat)
  ((stretch K (hinting P.L1.step y.2.2.1) (hinting P.L2.step y.2.2.2) (low y.1) y.2.1).run (some first.reverse)).2.bind fun l =>
    let M := l.foldl (fun M s => s.1.write s.2 M) 0
    if M < 256 ^ P.body then some (toLE P.body M) else none
def judge (F : Tables) (k : Public P) (b : FastInput P) (claim : Bytes) : Option (Stored P) → Verdict P
  | none => .walk
  | some y => if ¬ Bounded y.view then .bound else if ¬ guard (expand k b claim y) claim y then .guard
      else .passed y.view (encode F k.K y.view)
def attempt (T : Lits) (rule : Rule) (k : Key P) (x : Input) (rnd : Seed) (b : FastInput P) (claim : Bytes) (a : ℕ) :
    Option (Verdict P) := do
  let t ← ask P H (hashIn P k.pk x 3 (List.ofFn k.seed ++ List.ofFn rnd ++ Lattice.toLE 2 a)) (P.coin * (P.draws + P.T))
  let y := drawState T (pad t _)
  let ch ← challenge (P := P) H k.pk x ((expand k.toPublic b claim y).2.message claim)
  pure (judge T.F k.toPublic b claim (walk rule k.S (fun j => ch[j]) (fun j => coin P (pad t _) (P.draws + j)) y))
def untilBody (f : ℕ → Option (Verdict P)) : List ℕ → Option (Option Bytes × List (Verdict P))
  | [] => pure (none, [])
  | a :: l => do
    let v ← f a
    if v.body.isSome then pure (v.body, [v]) else (fun r => (r.1, v :: r.2)) <$> untilBody f l
/-- The proof, the claim and the verdicts. -/
def prove (T : Lits) (rule : Rule) (k : Key P) (x : Input) (rnd : Seed) : Option (Option Bytes × Option Bytes × List (Verdict P)) := do
  let b ← inputVec P H k.pk x
  let w := dot b k.S.k
  match claimOf P fun i => w[i] with
  | none => pure (none, none, [])
  | some claim => do
    let r ← untilBody (attempt H T rule k x rnd b claim) (List.range 4096)
    pure (r.1.map (· ++ claim), some claim, r.2)
end Vrf.Lattice.Exec
