import Vrf.Vole.CipherSound.Proof.Rare
/-! # The verifier's run names a lucky call -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Gadget Fintype Equiv Function
variable {X α : Type} {RX : X → Type} {P : Params} {b : Bool} (A : Split P RX) (a : Blk → Perm Blk) (n : ℝ) {ε : ℝ} (D : P.R.Doom ε)

theorem val_left {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (t : Table (Two R R')) (p : Prog Q R α) :
    val t (Core.left p) = val (fun z => t (.inl z)) p := val_via t _ p
/-- The proof, as one for the plain hashes. -/
def plainProof (π : Proof (A.opsB b)) : Proof (ops P) := ⟨π.1, π.2, π.3, π.4, π.5, π.6.1, π.6.2, π.6.3, π.6.4, π.6.5, π.6.6, π.6.7⟩
/-- What the run reads. -/
structure Trace (P : Params) where
  (x : Ctx P) (κ : Addr P → Blk) (M : P.R.Mat) (χ : Fin P.nh → P.G.K) (h₃ : Dg) (l : Option P.G.Chal)
def restB (y : P.St × Proof (A.opsB b)) (σ : Dg) (κ : Addr P → Blk) (f : P.S.First) (q : P.S.Tags) : Prog (Z P) (V P) (Trace P) := do
  let π := y.2.later; let Δ := P.G.lift π.c
  let d ← all fun r => hash (.lane (P.lane f.1 r))
  let h₁ ← hash (.first σ d (P.shown (A.name y.1)) f.2.1 f.2.2)
  let M ← (chain P).one h₁
  let β := P.R.beta y.1 () M.1 π.α q Δ
  let h₂ ← hash (.second h₁ π.α β)
  let χ ← (chainB P b).chi h₂
  let a₀ := Rel.const (P.R.batch y.1 () [((), ())] χ) π.a q Δ
  let h₃ ← (chainB P b).third h₂ π.a a₀
  pure ⟨⟨A.salt y.1, σ, f, d, P.shown (A.name y.1), h₁, π.α, β, h₂, π.a, a₀⟩, κ, M.1, χ, h₃, ← (chain P).last h₃ π.ctr⟩
def inner (y : P.St × Proof (A.opsB b)) : Prog (Z P) (V P) (Option (Trace P)) := do
  let σ ← hash (.salt (A.salt y.1))
  let κ ← all fun u : Addr P => aes256 σ (addrB u)
  (← (ops P).recover σ (plainProof A y.2)).elim (pure none) fun r => some <$> restB A y σ κ r.1 r.2
/-- The last call that is named. -/
def choice (y : P.St × Proof (A.opsB b)) (r : Trace P) (U : List Dg) : Z₂ P X :=
  let S := pts (bothOf a) r.κ r.x.f
  if P.R.LuckyLine y.1 () S r.M then .inl (.inl (.first r.x.σ r.x.d r.x.y r.x.f.2.1 r.x.f.2.2))
  else if P.R.LuckyChi y.1 () (P.R.passLine y.1 () S r.M r.x.α r.x.β) [((), ())] r.χ ∨ (b ∧ r.x.L₃ U b r.h₃) then
    .inl (.inl (.second r.x.h₁ r.x.α r.x.β))
  else if r.x.L₃ U b r.h₃ then .inl (.inl (.third r.x.h₂ r.x.A r.x.a₀)) else .inr (r.h₃, y.2.later.ctr)
def Passes (y : P.St × Proof (A.opsB b)) (r : Trace P) (s : P.St) : Prop := y.2.later.c ≠ 0 ∧ r.l = some y.2.later.c ∧ s = y.1 ∧
  D.False y.1 () () ∧ (pts (bothOf a) r.κ r.x.f).ncard ≤ n
def traceB (y : P.St × Proof (A.opsB b)) : Prog (Z P ⊕ X) (V₀ RX P) (Option ((Fin 12 → Z₂ P X) × Z₂ P X)) := do
  let r ← Core.left (inner A y)
  let u ← logged (A.resolve (A.name y.1))
  pure (r.bind fun r => if Passes A a n D y r u.1 then some (fun j => .inl (.inl (r.x.point j)), choice A a y r (used u.2)) else none)

/-! ## Counts -/
/-- Calls of AES-128 and of X are free. -/
def paid₀ : Z P ⊕ X → Bool := Sum.elim paid fun _ => false
theorem reads_logged {Q β : Type} {R : Q → Type} {o o' : Q → Bool} {p : Prog Q R β} {k} (h : NoDraw p) (c : Law.Calls o p k)
    (m : ∀ x, (o' x).toNat ≤ (o x).toNat) : Reads Qrom.all o' (logged p) k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact h
  | ask x f ih => exact ⟨rfl, (m x).trans c.1, fun v => ((ih v (h v) (c.2 v)).mono (by have := m x; omega)).map _⟩
theorem hash_reads (z : Pt P) : Reads Qrom.all paid (hash z) 1 := reads_call _
theorem aes_reads (k x) : Reads Qrom.all paid (aes256 (P := P) k x) 1 := reads_call _
theorem inner_reads (y : P.St × Proof (A.opsB b)) : Reads Qrom.all paid (inner A y) (nv P) := by
  have r (σ κ f q) : Reads Qrom.all paid (restB A y σ κ f q)
      (card (Fin 8) * 1 + (1 + (card (Fin 4 × P.R.Col) * 1 + (1 + (card (Fin P.nh) * 1 + (1 + (1 + 1 + 0))))))) := by
    refine Reads.bind ?_ fun _ => Reads.bind (hash_reads _) fun _ => Reads.bind ?_ fun _ => Reads.bind (hash_reads _) fun _ =>
      Reads.bind ?_ fun _ => Reads.bind ?_ fun _ => Reads.bind (Reads.bind (aes_reads _ _) fun _ => ?_) fun _ => ?_
    · exact reads_all' fun _ => hash_reads _
    · exact (reads_all' fun _ => aes_reads _ _).map _
    · cases b
      exacts [reads_all' fun _ => (aes_reads _ _).map _, trivial]
    · cases b
      exacts [hash_reads _, trivial]
    · split_ifs
      · exact (hash_reads _).map _
      · trivial
    · trivial
  have s : Reads Qrom.all paid (inner A y) (1 + (card (Addr P) * 1 + (∑ i, 2 ^ (P.G.n i + 1) * (blocks P i + 2) + 2 * card P.G.E +
      (card (Fin 8) * 1 + (1 + (card (Fin 4 × P.R.Col) * 1 + (1 + (card (Fin P.nh) * 1 + (1 + (1 + 1 + 0)))))))))) := by
    refine Reads.bind (hash_reads _) fun σ => Reads.bind ?_ fun κ => Reads.bind (recover_reads ..) fun o => ?_
    · exact reads_all' fun _ => aes_reads _ _
    · cases o with
      | some o => exact (r σ κ _ _).map _
      | none => trivial
  refine s.mono ?_
  have := card_addr (P := P)
  have e : ∑ i, 2 ^ (P.G.n i + 1) * (2 * blocks P i + 4) = 2 * ∑ i, 2 ^ (P.G.n i + 1) * (blocks P i + 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have c : card P.R.Col = 128 + P.tl + (P.dm + P.nq) := by
    simp only [card_sum, card_fin, card_empty, Nat.add_zero]; congr 2; exact (card_congr (.refl _)).trans (card_fin _)
  simp only [nv, e, card_prod, c, card_fin]
  omega
theorem trace_reads (ok : A.Ok) (y : P.St × Proof (A.opsB b)) : Reads Qrom.all paid₀ (traceB A a n D y) (nv P + A.n) :=
  Reads.bind (reads_left (a := Qrom.all) (inner_reads A y) |> fun u => by
    convert u using 1 <;> funext c <;> cases c <;> rfl) fun _ =>
    Reads.bind (n := 0) (reads_logged (ok.plain _) (ok.calls _) fun c => by rcases c with (z | z | z) | z <;> simp [paid₀, paid])
      fun _ => trivial

/-! ## On tables -/
variable {A a n D}
theorem hash_val (t : Table (V P)) (z) : val t (hash z) = t (.inl z) := rfl
theorem one_val (t : Table (V P)) (h) : (val t ((chain P).one h)).1 = mat fun x => t (.inr (.inr (h, true, ctr₁ P x))) := by
  simp only [chain, val_map, val_all]; rfl
theorem chi_val (t : Table (V P)) (h) : val t ((chain P).chi h) = fun k => P.toK (t (.inr (.inr (h, true, ctr₂ P k)))) :=
  val_all t fun k : Fin P.nh => P.toK <$> aes256 h k
attribute [local irreducible] val num low Rel.beta Rel.const Rel.batch in
theorem rest_val (t : Table (V P)) (y : P.St × Proof (A.opsB b)) (σ κ f q) :
    let r := val t (restB A y σ κ f q); let C := (A.opsB b).C; let π := y.2.later
    r.x.name = A.salt y.1 ∧ r.x.y = P.shown (A.name y.1) ∧ r.x.σ = σ ∧ r.x.f = f ∧ r.κ = κ ∧ r.x.α = π.α ∧ r.x.A = π.a ∧
    (∀ i, t (.inl (.lane (P.lane f.1 i))) = r.x.d i) ∧ t (.inl (.first σ r.x.d r.x.y f.2.1 f.2.2)) = r.x.h₁ ∧
    t (.inl (.second r.x.h₁ r.x.α r.x.β)) = r.x.h₂ ∧ val t ((chainB P b).third r.x.h₂ r.x.A r.x.a₀) = r.h₃ ∧
    r.M = mat (fun x => t (.inr (.inr (r.x.h₁, true, ctr₁ P x)))) ∧
    r.χ = val t ((chainB P b).chi r.x.h₂) ∧ r.l = val t ((chain P).last r.h₃ π.ctr) ∧
    r.M = (C.c₁ t y.1 σ f π).1 ∧ r.x.β = C.β t y.1 σ f q π ∧ r.χ = C.χ t y.1 σ f q π ∧ r.x.a₀ = C.a₀ t y.1 σ f q π ∧
    r.h₃ = C.h₃ t y.1 σ f q π := by
  intro r C π
  have hh := hash_val t
  have one := one_val t
  let d : Fin 8 → Dg := val t (all fun r => hash (.lane (P.lane f.1 r)))
  have hd (i) : t (.inl (.lane (P.lane f.1 i))) = d i := by simp only [d, val_all, hh]
  have h₀ : C.h₁ t y.1 σ f π = val t (hash (.first σ d (P.shown (A.name y.1)) f.2.1 f.2.2)) :=
    val_bind t (all fun r => hash (.lane (P.lane f.1 r))) _
  have h₁ := h₀.trans (hh _)
  have c₁ : C.c₁ t y.1 σ f π = val t ((chain P).one (C.h₁ t y.1 σ f π)) := rfl
  have h₂ : (C.stage t y.1 σ f q π P.R.more).1 = t (.inl (.second (C.h₁ t y.1 σ f π) π.α (C.β t y.1 σ f q π))) := hh _
  have χ : C.χ t y.1 σ f q π = val t ((chainB P b).chi (C.stage t y.1 σ f q π P.R.more).1) := rfl
  have h₃ : C.h₃ t y.1 σ f q π = val t ((chainB P b).third (C.stage t y.1 σ f q π P.R.more).1 π.a (C.a₀ t y.1 σ f q π)) := rfl
  have e : r = ⟨⟨A.salt y.1, σ, f, d, P.shown (A.name y.1), C.h₁ t y.1 σ f π, π.α, C.β t y.1 σ f q π,
      (C.stage t y.1 σ f q π P.R.more).1, π.a, C.a₀ t y.1 σ f q π⟩, κ, (C.c₁ t y.1 σ f π).1, C.χ t y.1 σ f q π,
      C.h₃ t y.1 σ f q π, val t ((chain P).last (C.h₃ t y.1 σ f q π) π.ctr)⟩ := by
    simp only [r, restB, val_bind, val_pure]
    rw [← h₀]; rfl
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd, h₁.symm, h₂.symm, h₃.symm, c₁ ▸ one _, χ, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem inner_val (t : Table (V P)) (y : P.St × Proof (A.opsB b)) : let σ : Dg := t (.inl (.salt (A.salt y.1)))
    val t (inner A y) = (val t ((ops P).recover σ (plainProof A y.2))).map fun r => val t (restB A y σ (saltKeys t σ) r.1 r.2) := by
  simp only [inner, val_bind, val_all]
  change val t (Option.elim (val t ((ops P).recover (t (.inl (.salt (A.salt y.1)))) _)) _ _) = _
  cases val t ((ops P).recover (t (.inl (.salt (A.salt y.1)))) (plainProof A y.2)) with
  | none => rfl
  | some r => exact val_map ..
/-- An accepted false statement has a bad salt, or a trace. -/
theorem trace_some {t : Table (V₀ RX P)} (ha : ∀ x, t (.inl (.inr (.inl x))) = bothOf a x) {y : P.St × Proof (A.opsB b)} (v : val t (A.verifyB y) = true)
    (u : D.False y.1 () ()) : (∃ f, n < (Count.pointSet (ops P) (fun z => t (.inl z)) (t (.inl (.inl (.salt (A.salt y.1))))) f).ncard) ∨
    (val t (traceB A a n D y)).isSome := by
  simp only [Split.verifyB, val_bind, val_pure, val_left, Bool.and_eq_true, decide_eq_true_eq, Ops.verify] at v
  obtain ⟨v, s⟩ := v
  rw [show (A.opsB b).recover (val (fun z => t (.inl z)) ((opsB P b).salt (A.salt y.1) y.2.sent)) y.2 =
    (ops P).recover (t (.inl (.inl (.salt (A.salt y.1))))) (plainProof A y.2) from rfl] at v
  simp only [traceB, val_bind, val_left, val_pure, inner_val]
  rcases e : val (fun z => t (.inl z)) ((ops P).recover (t (.inl (.inl (.salt (A.salt y.1))))) (plainProof A y.2)) with _ | ⟨f, q⟩
  · simp [e] at v
  rw [e] at v
  have v := ((replays _ _ _ _ _ _ _ _ _ _ _ _ _).2).1 v
  refine or_iff_not_imp_left.2 fun good => ?_
  obtain ⟨-, -, -, hf, hκ, -, -, -, -, -, -, -, -, hl, -, -, -, -, h₃⟩ :=
    rest_val (A := A) (fun z => t (.inl z)) y (t (.inl (.inl (.salt (A.salt y.1))))) (saltKeys (fun z => t (.inl z)) _) f q
  rw [Option.map_some, Option.bind_some, if_pos ⟨v.1, by rw [hl, h₃]; exact v.2, by rw [← val_map t Prod.fst, logged_fst]; exact s, u,
    by rw [hf, hκ, ← funext ha, pts_eq fun z => t (.inl z)]; exact not_lt.1 fun l => good ⟨f, l⟩⟩]
  rfl
end Vrf.Vole.Cipher
