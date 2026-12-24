import Vrf.Transparency.Statement.Directory
import Vrf.Transparency.Statement.AsconKeys
import Vrf.Transparency.Main.AsconNets
import Vrf.Transparency.Main.Labels
import Vrf.Transparency.Statement.Agreement
import Vrf.Transparency.Statement.Known
import Vrf.Transparency.Statement.Even
import Vrf.Transparency.Statement.HiddenMany
import Vrf.Transparency.Proof.SeedHeap
/-! # The proof systems of the Ascon directories, at ref.py's parameters -/
noncomputable section
namespace Vrf.Transparency
open Common Fintype Vrf.Nizk Vrf.Vole Vrf.Math Nets Function Alternating

/-- ref.py's `Padded`: eleven groups of `2^11` leaves on FAEST's tree, degree `dm + 1`, `g` bits of work, at most `cap` seeds and `c`
counters (the script allows `2^32`). The witness, the pads and the constraints are filled in by `wrap`. -/
def padded (dm g cap c t : ℕ) : Whole where
  G := Crt.even 11 121
  Tail := Empty
  Pad := Empty
  Com := Bits (Fin 256)
  dm := dm
  ln := 4
  z := { Salt := Bits (Fin 128), Sent := Bits (Fin 128), D := Bits (Fin 256), Key := Unit, counters := c, num := 1
         den := 2 ^ g, covers := false, binds := true }
  co := .fresh
  t := t
  Seed := Bits (Fin 128)
  P := ℕ
  R := plain (St := Unit) (NQ := Empty) (NH := Empty) nofun nofun
  sa := .hashed
  tree := let l := Vrf.Batch.AsconBatch.order (Crt.even 11 121).n 11
    (Vrf.Batch.AsconBatch.heap l.length (l.getD · ⟨0, 0⟩) 2, Vrf.Batch.AsconBatch.heap l.length (l.getD · ⟨0, 0⟩) 3)
  cap := cap
  formed :=
    have m := Vrf.Batch.AsconBatch.mem_order (Crt.even 11 121).n 11 (by decide : ∀ i : Fin 11, Crt.depth 11 121 i - 1 + 1 ≤ 11)
    Vrf.Batch.AsconBatch.formed_heap _ _ (Vrf.Batch.AsconBatch.order_nodup _ _) m
      (List.subperm_of_subset (l₁ := [⟨0, 0⟩, ⟨1, 0⟩]) (by simp) fun x _ => m x).length_le
/-- The two sets meet the page's sizes, and a verifier with `r` rounds makes at most `90,752 + 2r` calls. -/
def PaddedSized : Prop := ∀ c t, Lists.Sized (padded 8 9 106 c t) ∧ Lists.Sized (padded 14 10 109 c t) ∧
  ∀ dm g cap r, calls (padded dm g cap c t) r = 90752 + 2 * r

variable (K S : Type) [Field K] [Algebra F2 K] [Fintype S] [Nonempty S] (long : Bool)
theorem asconBacks : Backs (labelling (S := S) (E (long := long))) (asconKeys K S long) := ⟨fun _ _ => .rfl, fun _ _ _ => rfl⟩
/-- The rotation circuit reads the odd generation first. -/
def asconRotation : Rotation (asconBacks K S long) where
  ok p k y := Row E ⟨true, k false, p.1.α, p.1.β⟩ ⟨false, k true, p.2.α, p.2.β⟩ y.1 y.2
  check :=
    { R := Fin 2 × Bit, W := Net.Used (rotation long), outs := 320, top := 24, gates d := (0 :: List.replicate 24 320).getD d 0
      circuit p := Net.circuit _ _ rotation_layered (p.2.α / p.1.α, p.2.α / p.1.α * p.1.β + p.2.β)
      row y := spell ![y.1, y.2]
      top_eq _ := (rotation_shape _).1
      outs_eq _ := (List.length_map _).trans (by simp)
      gates_eq _ := (rotation_shape _).2
      spec _ k _ := rotation_accepts _ k _ _ }
  flip p := !p.odd
  exact := fun p p' k k' y ⟨j, a, b⟩ => by
    have n : p.odd ≠ p'.odd := by rw [show p.odd = _ from a, show p'.odd = _ from b]; simp
    refine ((exact_label E ⟨p.odd, k, p.α, p.β⟩ ⟨p'.odd, k', p'.α, p'.β⟩ n).2.2 y.1 y.2).symm.trans ?_
    cases h : p.odd <;> simp [Rotates, Row, gamma, delta, h ▸ n]

/-! ## The anchored directory -/
def anchoredDirect (n : ℕ) : Job (asconKeys K S long) ((cipher long).rel (S := S)) :=
  { (asconBacks K S long).direct n with
    claim s := .direct s.1 (List.ofFn s.2)
    iff := ((asconBacks K S long).direct n).iff }
def anchorCheck : Check (asconKeys K S long).bits Unit (Pub S F320) (Anchored.AnchorRow F320)
    fun p k a => (cipher long).anchorOk p (k ()) a where
  R := Fin 6 × Bit
  W := Net.Used (anchor long)
  outs := 640
  top := 36
  gates d := (0 :: (if long then 544 else 576) :: .replicate 11 320 ++ (if long then 416 else 384) ::
    .replicate 11 640 ++ .replicate 12 320 : List ℕ).getD d 0
  circuit p := Net.circuit _ _ anchor_layered (p.α, p.β)
  row a := spell ![a.y, a.t, a.c, a.h₀, a.h₁, a.h₂]
  top_eq _ := (anchor_shape _).1
  outs_eq _ := (List.length_map _).trans (by simp)
  gates_eq _ := (anchor_shape (long := long) _).2
  spec p k a := anchor_accepts p (k ()) a
def carryCheck : Check (asconKeys K S long).bits Bool (Fin 4 → F320) (Anchored.CarryRow F320 (Fin 160 → F2))
    fun γ k a => (cipher long).carryOk γ (k false) (k true) a where
  R := Fin 12 × Bit ⊕ Fin 160 ⊕ Fin 3
  W := Net.Used (carry long)
  outs := 480
  top := 38
  gates d := (0 :: (if long then 1408 else 1472) :: .replicate 11 960 ++ (if long then 832 else 768) ::
    .replicate 11 1280 ++ .replicate 12 640 ++ [480, 160] : List ℕ).getD d 0
  circuit γ := Net.circuit _ _ carry_layered γ
  row := carryRow
  top_eq _ := (carry_shape _).1
  outs_eq _ := (List.length_map _).trans (by simp)
  gates_eq _ := (carry_shape (long := long) _).2
  spec γ k a := carry_accepts γ k a
variable {ν : ℕ} (o : (Fin ν → Bool) ≃ Fin (2 ^ ν))
def anchorJob : Job (asconKeys K S long) ((cipher long).rel (S := S)) where
  κ := Unit
  N := Empty
  R := (anchorCheck K S long).R
  W := (anchorCheck K S long).W
  z := _
  A := (anchorCheck K S long).task F320 F320 o (St := Pub S F320 × (Fin (2 ^ ν) → Anchored.AnchorRow F320)) (fun s _ => s.1) (·.1) (·.2)
  π := .one
  claim s := .anchors s.1 (List.ofFn s.2)
  turn _ := .refl _
  iff t w := by
    simp only [Task.Means, Check.task, (anchorCheck K S long).spec, Pairing.one, Anchored.Cipher.rel, List.forall_mem_ofFn_iff,
      Equiv.refl_apply, Prod.ext_iff]
    simp [eq_comm, and_left_comm, asconKeys, Anchored.Cipher.opens, cipher]
    exact fun _ _ => forall_congr' fun _ => (anchorCheck K S long).spec _ (fun _ => w.1) _
def carryJob : Job (asconKeys K S long) ((cipher long).rel (S := S)) where
  κ := Bool
  N := Empty
  R := (carryCheck K S long).R
  W := (carryCheck K S long).W
  z := _
  A := (carryCheck K S long).task F320 F320 o
    (St := (Pub S F320 × Pub S F320) × (Fin 4 → F320) × (Fin (2 ^ ν) → Anchored.CarryRow F320 (Fin 160 → F2)))
    (fun s b => cond b s.1.2 s.1.1) (·.2.1) (·.2.2)
  π := .two
  claim s := .carry s.1.1 s.1.2 s.2.1 (List.ofFn s.2.2)
  turn _ := .refl _
  iff t w := by
    simp only [Task.Means, Check.task, (carryCheck K S long).spec, Pairing.two, Anchored.Cipher.rel, List.forall_mem_ofFn_iff,
      Equiv.refl_apply, Bool.forall_bool]
    simp [and_assoc, asconKeys, Anchored.Cipher.opens, cipher]
    exact fun _ _ => forall_congr' fun _ => (carryCheck K S long).spec _ (if · then w.2 else w.1) _
/-- Lookups of at most `D` labels, anchor checks of `2^ν` rows and carry checks of `2^ν'` rows. -/
def anchoredJobs {ν' : ℕ} (o' : (Fin ν' → Bool) ≃ Fin (2 ^ ν')) (D : ℕ) :
    Fin (D + 1) ⊕ Bool → Job (asconKeys K S long) ((cipher long).rel (S := S))
  | .inl n => anchoredDirect K S long n | .inr false => anchorJob K S long o | .inr true => carryJob K S long o'

/-! ## Claims

`long` selects the key size, `c` is the number of counters, and `t` bounds the proofs that share a salt. -/
/-- The rounds of each job: at most `25ν + 608` for a rotation, and `39ν + 1,110` in the anchored directory. -/
def AsconRounds : Prop := ∀ (K S : Type) [Field K] [Algebra F2 K] [Fintype S] [Nonempty S] long (ν ν' D : ℕ) o o',
  (∀ i, ((asconRotation K S long).jobs (ν := ν) o D i).z.steps.length ≤ 25 * ν + 608) ∧
  ∀ i, (anchoredJobs K S long (ν := ν) (ν' := ν') o o' D i).z.steps.length ≤ 39 * max ν ν' + 1110
/-! The right sides of the theorems below. `ε` holds the advantages of the distinguishers for single generations, and `ν` is the
larger size of shard. -/
section
variable (c t ν D N q n : ℕ)
/-- The terms for hiding in Theorem 2. -/
def hiding2 : ℝ := 2 * (N + 1) * ((D + 2) * zkErr (padded 8 9 106 c t) (25 * ν + 608) (q + n * (2 * c + 50 * ν + 91968)) n)
def bound2 (ε : Bool → Bool → Bool → Fin N → ℝ) : ℝ :=
  hiding2 c t ν D N q n + 4 * N * (2 ^ (128 + 8 * long.toNat) / 2 ^ 320) + ∑ b, ∑ two, ∑ test, ∑ j, ε b two test j
/-- Theorem 3 without the finder: extraction for `p` proofs, and `s` for sums. -/
def bound3 (p : ℕ) (s : ℝ) : ℝ := (D + 3) * extErr (padded 8 9 106 c t) (39 * ν + 1110) q 0 p + s
/-- Theorem 4, where `s` is the cost of the hidden entries. -/
def bound4 (a q' : ℕ) (ε : Bool → Bool → Fin N → ℝ) (s : ℝ) : ℝ :=
  2 * ((D + 3) * zkErr (padded 8 9 106 c t) (39 * ν + 1110) (q + n * (2 * c + 78 * ν + 92972)) n) +
  2 * N * (2 ^ (128 + 8 * long.toNat) / 2 ^ 320) + ∑ b, ∑ test, ∑ j, ε b test j + s + 2 * (a * N) * (q' + a * N) / 2 ^ 320
/-- Theorem 3 with at most `m` keys for a public key, `q'` queries for challenges and `n` rotations. -/
def bound3Few (m q' p : ℕ) (εs : ℝ) : ℝ := bound3 c t ν D q p ((q' + n) * m ^ 2 * εs)
/-- Theorem 3 with two more proofs to verify for each challenge. -/
def bound3Known (q' p : ℕ) (εs : ℝ) : ℝ := bound3 c t ν D q (p + 2 * (q' + n)) ((q' + n) * εs)
end
/-- **Theorem 2 for the Ascon directory,** at ref.py's parameters, with separate hashes for each shape of proof. -/
def Theorem2Ascon : Prop := ∀ (X S : Type) [Fintype S] [Nonempty S] long (N : ℕ) [NeZero N] (c t ν D q n : ℕ) o e
    (cut : List (F320 × F320) → List (List (F320 × F320))),
  let F := padded 8 9 106 c t
  let J := (asconRotation F.G.K S long).jobs (ν := ν) o D
  let L := labelling (S := S) (E (long := long))
  let Γ := directory F e J
  let W := Alternating.world (X := X) (S := S) (F := F320) (directoryLaw F e J)
  ∀ A : Attacker _ X F320 F320 _ _ _ _ N, 0 < t → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, (run cut b A).Fits q n) →
  |W.Pr (L.real Γ (Prod.fst <$> run cut false A)) - W.Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
    bound2 long c t ν D N q n fun b two test j => |weakPrf W (fun k => E (long := long) k)
      (reduction j (L.teller Γ id Says.pubs two test j ((fun r => r.1 ∧ (two → r.2 = some j)) <$> run cut b A)))|
/-- **The audit of section 2** for the Ascon directory, against `q` queries and `p` proofs: one root gives one answer, and entries stay. -/
def AuditAscon : Prop := ∀ (G S Pk D N : Type) [Fintype S] [Nonempty S] (R : G → Type) (H : Env G R) long (c t ν m q p : ℕ) o e
    (pub : Pk → Pub S F320) (T : Merkle.Tree Pk F320 D N),
  let F := padded 8 9 106 c t
  let J := (asconRotation F.G.K S long).jobs (ν := ν) o m
  let L := labelling (S := S) (E (long := long))
  let Γ := directory F e J
  let W := rom H (directoryLaw F e J)
  let ε := (m + 2) * extErr F (25 * ν + 608) q 0 p
  (∀ B, Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B →
    Agreement.Twice.forks L pub T Γ W B ≤ ε + W.Pr ((·.isSome) <$> Agreement.Twice.finder L pub T Γ B)) ∧
  ∀ B, T.Apart → Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B →
    Agreement.Run.forks L pub T Γ W B ≤ ε + W.Pr ((·.isSome) <$> Agreement.Run.finder L pub T Γ B)
open Anchored in
/-- **Theorem 3 for the anchored directory,** for clients that see roots and paths. -/
def Theorem3Ascon : Prop := ∀ (X S C Sd A G N : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (R : G → Type) (E : Env G R)
    long (c t ν ν' D n links m q q' p : ℕ) (εs : ℝ) o o' e (H : Hash X S F320 C Sd) (T : Merkle.Tree (Pk S F320) F320 F320 N),
  let F := padded 8 9 106 c t
  let J := anchoredJobs F.G.K S long (ν := ν) (ν' := ν') o o' D
  let Γ := directory F e J
  let W := rom (Core.beside E (.random fun _ => unif _)) (directoryLaw F e J)
  ∀ B : World (Others R S F320 C A Sd) _ (Rooted X _ S F320 _ C A _ N n), T.Apart → 0 ≤ εs → (cipher long).Sums links εs →
  (cipher long).Few m → Law.Calls Sum.isRight B q → Law.Calls (· matches .inl (.inr _)) B q' → Leaves (·.proofs.length ≤ p) B →
  Rooted.forks (cipher long) H T Γ W B links ≤ bound3Few c t (max ν ν') D q n m q' p εs +
    W.Pr ((·.isSome) <$> Rooted.finder (cipher long) H T Γ B)
open Anchored in
/-- The same where the challenge hashes the two proofs of knowledge and the auditors verify them. -/
def Theorem3KnownAscon : Prop := ∀ (X S C Sd A G N : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (R : G → Type) (E : Env G R)
    long (c t ν ν' D n links q q' p : ℕ) (εs : ℝ) o o' e (H : Hash X S F320 C Sd) (T : Merkle.Tree (Pk S F320) F320 F320 N),
  let F := padded 8 9 106 c t
  let J := anchoredJobs F.G.K S long (ν := ν) (ν' := ν') o o' D
  let Γ := directory F e J
  let W := rom (Core.beside E (.random fun _ => unif _)) (directoryLaw F e J)
  ∀ know (B : World (Others R S F320 C A Sd) _ (Rooted X _ S F320 _ C A _ N n)), T.Apart → 0 ≤ εs → (cipher long).Sums links εs →
  Law.Calls Sum.isRight B q → Law.Calls (· matches .inl (.inr _)) B q' → Leaves (·.proofs.length ≤ p) B →
  wins Γ W (challenged Rooted.toFork B) (·.1.proofs) (fun r => r.1.Small links ∧ r.1.Knows H know ∧
      r.1.Passes (cipher long) H T (r.1.proofs.map (·.1)) r.2 ∧ ¬ r.1.Agrees (cipher long) H) ≤
    bound3Known c t (max ν ν') D q n q' p εs +
    W.Pr ((·.isSome) <$> earlyFinder Γ (pok H know) (challenged Rooted.toFork B) (·.1.proofs)
      (fun r w => r.1.suspects (cipher long) H T (keys w)) (Sum.elim (·.Holds (cipher long) H) T.Holds))
open Anchored in
/-- **Theorem 4 for the anchored directory.** -/
def Theorem4Ascon : Prop := ∀ (X S C Sd : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] long (N : ℕ) [NeZero N]
    (c t ν ν' D q n m a q' first : ℕ) o o' e dig le cutA cut (hidden : X → Prop),
  let F := padded 8 9 106 c t
  let J := anchoredJobs F.G.K S long (ν := ν) (ν' := ν') o o' D
  let Γ := directory F e J
  let L := Anchored.labelling (cipher long).E
  let W := Anchored.world (directoryLaw F e J)
  ∀ A : Anchored.Attacker X _ S F320 _ C _ Sd _ N, let T b := Anchored.run (cipher long) dig le cutA cut first hidden b A
  0 < t → (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, Front.Fits (sealed (cipher long) (T b)) q n) →
  (∀ b, Law.Calls (· matches .inr (_, true, true, _)) (T b) m) → A.Fits a q' →
  |W.Pr (L.real Γ (sealed (cipher long) (T false))) - W.Pr (L.real Γ (sealed (cipher long) (T true)))| ≤
    bound4 long c t (max ν ν') D N q n a q' (fun b test j => |weakPrf W (fun k => E (long := long) k)
      (Anchored.reduction (L.teller Γ id Anchored.Says.pubs false test j (sealed (cipher long) (T b))))|)
      (∑ b, ∑ i ∈ Finset.range m, |weakPrf W (fun k => E (long := long) k) (sealer (cipher long) Γ i (T b))|)
open Anchored in
/-- The same, with one step under `m` keys for all hidden entries. -/
def Theorem4ManyAscon : Prop := ∀ (X S C Sd : Type) [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] long (N : ℕ) [NeZero N]
    (c t ν ν' D q n m a q' first : ℕ) o o' e dig le cutA cut (hidden : X → Prop),
  let F := padded 8 9 106 c t
  let J := anchoredJobs F.G.K S long (ν := ν) (ν' := ν') o o' D
  let Γ := directory F e J
  let L := Anchored.labelling (cipher long).E
  let W := Anchored.world (directoryLaw F e J)
  ∀ A : Anchored.Attacker X _ S F320 _ C _ Sd _ N, let T b := Anchored.run (cipher long) dig le cutA cut first hidden b A
  0 < t → (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, Front.Fits (sealed (cipher long) (T b)) q n) →
  (∀ b, Law.Calls (· matches .inr (_, true, true, _)) (T b) m) → A.Fits a q' →
  |W.Pr (L.real Γ (sealed (cipher long) (T false))) - W.Pr (L.real Γ (sealed (cipher long) (T true)))| ≤
    bound4 long c t (max ν ν') D N q n a q' (fun b test j => |weakPrf W (fun k => E (long := long) k)
      (Anchored.reduction (L.teller Γ id Anchored.Says.pubs false test j (sealed (cipher long) (T b))))|)
      (∑ b, |manyWeak W (fun k => E (long := long) k) (sealerAll (cipher long) Γ m (T b))|)
end Vrf.Transparency
