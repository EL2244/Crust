import Vrf.Lattice.Statement.Complete
/-! # The simulated prover, and the ideal game (proofs.md, section 6) -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Core Quantum Streams
variable (P : Params)

/-- One user. A request for a proof opens its input, and there is no corruption. -/
abbrev user (rule : Rule) := (scheme P rule).system ((scheme P rule).lasting 1 false true)
abbrev Ask := Asks (Fin 1 × Input) (UserAct Input Seed 1) Empty
abbrev Reply : Bytes ⊕ Ask → Type :=
  Two (fun _ => P.Stream) (Asks.Reply Output (UserAct.Ans Bytes (Leak P) (SecretKey P)) fun _ => Unit)
/-- An attacker gets the public key, calls the hash and makes requests. -/
abbrev Player (α : Type) := (Fin 1 → Bytes) → Prog (Bytes ⊕ Ask) (Reply P) α

/-- What the simulated prover knows of the key. -/
structure Public where
  (K : Head P) (K7 : Binding P) (repeats : List Bool)
def Public.pk {P : Params} (k : Public P) : Bytes := k.K.bytes ++ encodeT P.q k.K7.t
/-- The programmed points, newest first, and the answers given so far. -/
abbrev Notes := List (Bytes × P.Stream) × List ((Input × Seed) × Option Bytes × Leak P)
variable {P} {G D J : Type} {RG : G → Type}
/-- A request for a proof, with the claim as the only secret. Each end that passes the guard gets its challenge set to c mod 2. -/
def simProve (H : Bytes → Prog G RG P.Stream) (claim : Input → Prog G RG (Option Bytes)) (k : Public P) (x : Input) (rnd : Seed)
    (s : Notes P) : Prog G RG ((Option Bytes × Leak P) × Notes P) :=
  match s.2.find? (·.1 = (x, rnd)) with
  | some e => pure (e.2, s)
  | none => do
    let b := inputVec P (← H (hashIn P k.pk x 0 []))
    match ← claim x with
    | none => pure ((none, k.repeats, none, []), s.1, ((x, rnd), none, k.repeats, none, []) :: s.2)
    | some c => do
      let r ← untilBody (fun _ => sample ((ends P).map (judge k.K k.K7 b c))) (List.range 4096)
      let l ← r.2.foldlM (init := s.1) fun l v => match v with
        | .passed y _ => (fun σ => (hashIn P k.pk x 1 (y.message k.K k.K7 b c), overBits σ fun j => decide (Odd (y.1 j))) :: l) <$>
            sample (unif P.Stream)
        | _ => pure l
      let a := (r.1.map (· ++ c), k.repeats, some c, r.2)
      pure (a, l, ((x, rnd), a) :: s.2)
/-- A call of the hash. -/
def lookup (H : Bytes → Prog G RG P.Stream) (s : Notes P) (p : Bytes) : Prog G RG P.Stream :=
  (s.1.find? (·.1 = p)).elim (H p) fun e => pure e.2
/-- The games of steps 4 to 6, and the reductions. `first` makes the key and data d. `H` is the hash before any challenge is set,
and `secret` gives the claim and the digits of an input. -/
def simCode (first : J → Prog G RG (Public P × D)) (H : Public P × D → Bytes → Prog G RG P.Stream)
    (secret : Public P × D → Input → Prog G RG (Option Bytes × Bytes)) : Code (Fin 1 → Bytes) (Reply P) Prop J RG Prop where
  σ := (Public P × D) × Notes P
  first j := (fun k => (fun _ => k.1.pk, k, [], [])) <$> first j
  host
    | .inl p, s => (·, s) <$> lookup (H s.1) s.2 p
    | .inr (.output e), s => do pure (some (output (← H s.1 (hashIn P s.1.1.pk e.2 2 (← secret s.1 e.2).2))), s)
    | .inr (.act (.prove _ x rnd)), s =>
      (fun r => (r.1, s.1, r.2)) <$> simProve (H s.1) (fun x => Prod.fst <$> secret s.1 x) s.1.1 x rnd s.2
    | .inr (.act (.corrupt _)), s => pure (none, s)
    | .inr (.peek e), _ => e.elim
  last a _ := pure a

/-! ## Uniform keys -/
abbrev Ring (q : ℕ) := Digest.Poly 256 (ZMod q)
def uniformT (q r n : ℕ) [NeZero q] : PMF (Blocks r n) := (unif (Fin r → Fin n → Ring q)).map fun t a => liftVec (t a)
variable (P) [NeZero P.q]
/-- Layers 1 to 6 with uniform t_i. -/
def uniformHead (A : Shared P) : PMF (Head P) := do
  pure ⟨⟨← uniformT P.L1.q _ _, A.A1⟩, ⟨← uniformT P.L2.q _ _, A.A2⟩, ⟨← uniformT P.q _ _, A.A3⟩, ⟨← uniformT P.q _ _, A.A4⟩,
    ⟨← uniformT P.q _ _, A.A5⟩, ⟨← uniformT P.q _ _, A.A6⟩⟩
def repeatsLaw : PMF (List Bool) := (unif P.Stream).map (Secrets.repeats P)
/-- The input x of a point H(tag, data) of the key pk, if p is one. -/
def inputOf (pk : Bytes) (tag : Fin 256) (data : Input → Bytes) (p : Bytes) : Option Input :=
  if h : ∃ x, p = hashIn P pk x tag (data x) then some h.choose else none

theorem leaves_all {Q α : Type} {R : Q → Type} {E : α → Prop} (h : ∀ a, E a) : ∀ p : Prog Q R α, Leaves E p
  | .ret a => h a
  | .draw _ k => fun b => leaves_all h (k b)
  | .ask _ k => fun v => leaves_all h (k v)
/-- **The simulator.** Its key is uniform, and a private oracle gives the scalars w of each input. It sets H(2, digits) to
match the output once a proof has been requested. -/
def simulator (rule : Rule) : (user P rule).Sim :=
  let T := Two (Two (fun _ : Bytes => P.Stream) fun _ : Input => Fin P.m → Fin P.Q) fun _ : Fin 1 × Input => Option Output
  let H (p : Bytes) : Prog _ T P.Stream := call (R := T) (.inl (.inl p))
  let w (x : Input) : Prog _ T (Fin P.m → ℤ) := (fun w i => (w i).val) <$> call (R := T) (.inl (.inr x))
  { τ := Public P × Notes P, Z := Input, V := fun _ => Fin P.m → Fin P.Q
    ν := fun _ => unif _
    start := do
      let K ← sample (uniformHead P (← (shared P).via H))
      let k : Public P := ⟨K, ⟨← sample (uniformT P.q _ _), .draw _ _ _ P.q (← H (xofIn P 2 K.bytes))⟩, ← sample (repeatsLaw P)⟩
      pure (fun _ => k.pk, k, [], [])
    oracle := fun p s => (·, s) <$> lookup (fun p => do
      match inputOf P s.1.pk 2 (fun x => p.drop (hashIn P s.1.pk x 2 []).length) p with
      | none => H p
      | some x => if p = hashIn P s.1.pk x 2 (digits P (← w x)) then do
          let σ ← H p; pure (((← call (R := T) (.inr (0, x))).map (overBytes σ)).getD σ) else H p) s.2 p
    defined := fun _ _ => pure true
    agrees := fun a s => pure (a matches .prove .., s)
    act := fun
      | .prove _ x rnd, _, s => (fun r => (r.1, s.1, r.2)) <$> simProve H (fun x => claimOf P <$> w x) s.1 x rnd s.2
      | .corrupt _, _, s => pure (none, s)
    keeps := fun
      | .prove .., _ => leaves_all (fun _ => Bool.or_true _) _
      | .corrupt _, _ => rfl }
end Vrf.Lattice
