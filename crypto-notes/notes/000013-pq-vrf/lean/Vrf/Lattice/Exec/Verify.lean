import Vrf.Lattice.Exec.Keys
/-! # Executable forms: expansion, evaluation and verification -/
namespace Vrf.Lattice.Exec
open Common (Bytes)
variable {P : Params} (H : Hash)

/-- Runs `f` on each coefficient in order, and stores the results. -/
def eachStored {σ : Type} (n : ℕ) (f : Fin n → Fin 256 → StateM σ ℤ) : StateM σ (TV n) := Vector.ofFnM fun i => Vector.ofFnM (f i)
def hinted (δ : ℕ) {ℓ n : ℕ} : Cut ℕ ℓ n := fun _ W u => viewV <$> eachStored n fun i k => do
  let h ← if bucket δ W (u i k) < 32 then (hintTable (bucket δ W (u i k))).read else pure 0
  pure (u i k / W + way W (u i k) * h)
def hinting (δ : ℕ) {ℓ n : ℕ} (m : Blocks (ℓ + 1) n) : Cut Written ℓ n := fun d W u => viewV <$> eachStored n fun i k w =>
  let y := (u i k - m d i k) / W; let h := (y - u i k / W) * way W (u i k); let b := bucket δ W (u i k)
  (y, if b < 32 ∧ (h = 0 ∨ h = 1) then w.map ((hintTable b, h.toNat) :: ·) else if h = 0 then w else none)
/-- A form of Cut that stores its argument and its result. -/
def stored {σ : Type} {ℓ n : ℕ} (cut : Cut σ ℓ n) : Cut σ ℓ n := fun d W u s =>
  let u := tabV u; let r := cut d W (viewV u) s; let v := tabV r.1; (viewV v, r.2)
def stretch {σ : Type} (K : FastHead P) (cut1 : Cut σ P.L1.ℓ P.n1) (cut2 : Cut σ P.L2.ℓ P.n2) (c : R) (z : Vec P.n0) :
    StateM σ (TV P.n2) := do
  let φ1 := K.K1.phase c z
  let z1 := tabV (← P.L1.digits (stored cut1) (viewB φ1))
  let φ2 := K.K2.phase c (viewV z1)
  pure (tabV (← P.L2.digits (stored cut2) (viewB φ2)))

/-- What one layer of Fan stores: φ for each old vector, and the new vectors. -/
structure Fanned (r n : ℕ) where
  (Δ τ : ℕ) (φ : Array (TB r n)) (z : Array (TV n))
/-- Step 3 of Fan, on the stored φ. -/
def gather (Δ τ : ℕ) {r n : ℕ} (φ : Array (TB r n)) (j' : ℕ) : Vec n := fun i => .of fun u =>
  if h : j' % τ < φ.size then
    Fin.foldl r (fun s a => s + shift (a.val * τ) (part τ r (j' / τ) (coef (· / Δ) (viewB φ[j' % τ] a i))) u) 0
  else 0
def fanLayer (q Δ τ : ℕ) {r n n' : ℕ} (K : Fast r n n') (c : R) (z : ℕ → Vec n') : Fanned r n :=
  let φ := Array.ofFn fun j : Fin τ => (K.phase (strided τ j c) (z j)).map (·.map (·.map (· % (q : ℤ))))
  ⟨Δ, τ, φ, .ofFn fun j : Fin (r * τ) => tabV (gather Δ τ φ j)⟩
def Fanned.view {r n : ℕ} (f : Fanned r n) (j : ℕ) : Vec n := fun i => .of fun u =>
  if h : j < f.z.size then viewV f.z[j] i u else gather f.Δ f.τ f.φ j i u
variable (P) in
structure Fan where
  (f3 f4 f5 : Fanned 4 P.n2) (f6 : Fanned P.r6 P.n6)
def fan (K : FastHead P) (c : R) (z : Vec P.n2) : Fan P :=
  let f3 := fanLayer P.q P.Δ 1 K.K3 c fun _ => z
  let f4 := fanLayer P.q P.Δ 4 K.K4 c f3.view
  let f5 := fanLayer P.q P.Δ 16 K.K5 c f4.view
  ⟨f3, f4, f5, fanLayer P.q P.Δ 64 K.K6 c f5.view⟩

/-- The vector b, as a layer of one row. -/
abbrev FastInput (P : Params) := Fast 1 1 P.n6
def FastInput.view (b : FastInput P) : Vec P.n6 := b.K.A 0 0
variable (P) in
def inputVec (pk : Bytes) (x : Input) : Option (FastInput P) := do
  let d ← draws (← ask P H (hashIn P pk x 0 []) (room P.Q (256 * P.n6))) 0 P.Q (256 * P.n6)
  pure (.make P.Q (reach P) ⟨0, fun _ _ => .of _ (viewN d)⟩)
def dot (b : FastInput P) (z : Vec P.n6) : Vector ℤ P.m :=
  let s := b.phase 0 z; .ofFn fun i => at' (viewB s 0 0) i % P.Q
/-- The integer c as an element of R. -/
def const (c : ℤ) : R := .of fun u => if u = 0 then c else 0
/-- φ_j and ψ_j, for each test. -/
structure Cells (P : Params) where
  (φ : Vector (TV P.bind) P.T) (ψ : Vector (Vector ℤ P.m) P.T)
def cells (K7 : FastBinding P) (b : FastInput P) (claim : Bytes) (c : Fin P.T → ℤ) (z : ℕ → Vec P.n6) : Cells P :=
  let v : Vector ℤ P.m := .ofFn (centres P claim)
  ⟨.ofFn fun j => (K7.phase (const (c j)) (z j))[0].map (·.map (· % (P.q : ℤ))),
    .ofFn fun j => let d := dot b (z j); .ofFn fun i => (d[i] - c j * v[i]) % P.Q⟩
def Cells.message (C : Cells P) (claim : Bytes) : Bytes :=
  let Δ : ℤ := P.Δ; let GU : ℤ := P.G * P.unit claim.length
  Lattice.toLE 2 claim.length ++ claim ++
    (List.ofFn fun j : Fin P.T => (viewV C.φ[j]).list.flatMap fun φ : ℤ => Lattice.toLE P.cell (φ / Δ).toNat).flatten ++
    (List.ofFn fun j : Fin P.T => C.ψ[j].toList.flatMap fun ψ : ℤ => Lattice.toLE (P.logQ / 8) (ψ - ψ % GU).toNat).flatten
def challenge (pk : Bytes) (x : Input) (message : Bytes) : Option (Vector ℤ P.T) := do
  let t ← ask P H (hashIn P pk x 1 message) ((P.T + 7) / 8); pure (.ofFn (Lattice.challenge (pad t _)))
def out (pk : Bytes) (x : Input) (w : Fin P.m → ℤ) : Option (Vector (Fin 256) 32) := do
  let t ← ask P H (hashIn P pk x 2 (digits P w)) 32; pure (.ofFn (output (P := P) (pad t _)))
def evaluate (k : Key P) (x : Input) : Option (Vector (Fin 256) 32) := do
  let w := dot (← inputVec P H k.pk x) k.S.k; out H k.pk x fun i => w[i]

/-- Steps 3 and 4 of Verify. -/
def decode (F : Tables) (K : FastHead P) (body : Bytes) : (Vector ℤ P.T × TV P.n0 × TV P.n2) × ℕ := StateT.run (s := le body) do
  let cv ← Vector.ofFnM fun _ : Fin P.T => (fun s : ℕ => (s : ℤ) - 8) <$> F.c.read
  let z ← eachStored P.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> F.z.read
  pure (cv, z, ← stretch K (hinted P.L1.step) (hinted P.L2.step) (low fun j => cv[j]) (viewV z))
/-- Steps 2 to 6 of Verify, on a key that has passed step 1. -/
def verifyWith (F : Tables) (k : Public P) (x : Input) (proof : Bytes) : Option (Option (Vector (Fin 256) 32)) :=
  let body := proof.take P.body; let claim := proof.drop P.body
  if ClaimOk P claim then
    let r := decode F k.K body; let cv := r.1.1
    if r.2 = 0 then do
      let b ← inputVec P H k.pk x
      let f := fan k.K (low fun j => cv[j]) (viewV r.1.2.2)
      let ch ← challenge (P := P) H k.pk x ((cells k.K7 b claim (fun j => cv[j]) f.f6.view).message claim)
      if ∀ j : Fin P.T, cv[j] % 2 = ch[j] then some <$> out H k.pk x (centres P claim) else pure none
    else pure none
  else pure none
variable (P) in
def verifyOn (F : Tables) (A : Shared P) (pk : Bytes) (x : Input) (proof : Bytes) : Option (Option (Vector (Fin 256) 32)) :=
  if keyOk P pk then do verifyWith H F (← readPublic P H A pk) x proof else pure none
variable (P) in
def verify (F : Tables) (pk : Bytes) (x : Input) (proof : Bytes) : Option (Option (Vector (Fin 256) 32)) := do
  verifyOn P H F (← shared P H) pk x proof
end Vrf.Lattice.Exec
