import Vrf.Ring.Witness.Met
import Vrf.Ring.Quantum.MainAnyKey
import Vrf.Ring.Quantum.MainSound
import Vrf.Ring.Cipher.MainSound
import Vrf.Qrom.Witness.Counted
/-! # The premises of the theorems against quantum queries hold together, with players that query in superposition -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Qrom Vrf.Vole Scheme Code Fintype
open Quantum (Tabled)

section
variable {Q α : Type} {R : Q → Type} (y : Fin 2 → Q) (v : ∀ i, R (y i))
/-- One query in superposition over two points, which tests their answers, and then `p`. -/
def probing (p : Prog Q R α) : Prog Q R α :=
  (Quantum.Wit.deutsch.shadow ()).via (fun i => .ask (y i) fun r => .ret (if r = v i then 0 else 1)) >>= fun _ => p
theorem probing_counted {a o : Q → Bool} (h : ∀ i, a (y i)) {p : Prog Q R α} {n} (c : Law.Calls o p n) :
    Counted a o 1 1 1 n (probing y v p) := by
  simpa [probing] using (Qrom.Witness.oneQuery.1.via (f := fun i => .ask (y i) fun r => .ret (if r = v i then 0 else 1)) (a' := a) (o' := o)
    (k := 1) fun i => ⟨h i, Bool.toNat_le _, fun _ => trivial⟩).bind (n := n) fun _ => c
theorem via_free {Q' β : Type} {R' : Q' → Type} {o : Q → Bool} {g : (x : Q') → Prog Q R (R' x)} (h : ∀ x, (g x).Calls o 0)
    (p : Prog Q' R' β) : (p.via g).Calls o 0 := Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by simpa using h x) (.none _ 0)
theorem probing_calls {o : Q → Bool} (h : ∀ i, o (y i) = false) {p : Prog Q R α} {n} (c : Law.Calls o p n) : Law.Calls o (probing y v p) n := by
  simpa [probing] using lawCalls_bind (a := 0) (via_free (g := fun i => .ask (y i) fun r => .ret (if r = v i then 0 else 1))
    (fun i => ⟨by simp [h i], fun _ => trivial⟩) _).law fun _ => c
theorem probing_leaves {P : α → Prop} {p : Prog Q R α} (c : Leaves P p) : Leaves P (probing y v p) :=
  Hop.leaves_bind (Hop.leaves_true _) fun _ _ => c
end

/-- A random function on bits, as a side world. -/
abbrev Bit : Bool → Type := fun _ => Bool
/-- Liars against the three kinds of soundness: with one query over two points of the proof system's oracles, with one classical
call, and with a query and one simulated proof of another statement. -/
def Liars {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) : Prop :=
  ∃ (y : Fin 2 → S.Z) (v : ∀ i, S.RZ (y i)) (s : S.St) (c : S.St × S.Pf), y 0 ≠ y 1 ∧ s ≠ c.1 ∧
    Counted all Sum.isRight 1 1 1 0 (probing (R := Two (Two W.R Bit) S.RZ) (.inr ∘ y) v (.ret c)) ∧
    Law.Calls Sum.isRight (.ask (.inr (y 0)) fun _ => .ret c : S.Wide Bit _) 1 ∧
    Wants.Fits S (RG := Bit) (probing (.hash ∘ y) v (.ask (.prove s ()) fun _ => .ret c)) 1 1 0 1
theorem liars {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) (y : Fin 2 → S.Z) (s) (c : S.St × S.Pf) (hy : y 0 ≠ y 1) (hs : s ≠ c.1) : Liars S :=
  ⟨y, fun i => (S.ν (y i)).support_nonempty.some, s, c, hy, hs, probing_counted _ _ (fun _ => rfl) trivial, ⟨le_rfl, fun _ => trivial⟩,
    probing_counted _ _ (fun _ => rfl) ⟨le_rfl, fun _ => trivial⟩, probing_calls _ _ (fun _ => rfl) ⟨le_rfl, fun _ => trivial⟩⟩

/-- **Soundness at the code's parameters,** for a fresh salt of any length: in the model, on the code's calls and in the suite Aes. -/
theorem sound_met (s : ℕ) (W₀ : Ideal.World) : (Code.salted s).Sized ∧ (Code.salted s).Narrow ∧ (aes s In Bytes).Binds ∧
    Tabled (.random fun _ => unif Bool : Env _ Bit) all ∧ Liars ((Code.salted s).scheme In Bytes W₀) ∧
    ∃ u : (Code.salted s).Outputs (saltedLanes s) In Bytes, Liars ((Code.salted s).called _ In Bytes W₀ u) ∧ Liars ((aes s In Bytes).scheme u W₀) := by
  obtain ⟨u⟩ := outputs_exist (Code.salted s) (saltedLanes s) In Bytes
  obtain ⟨a, b, c, -⟩ := codeBinds s In Bytes
  let π : Proof ((Code.salted s).whole In Bytes).ops :=
    ⟨0#s, 0, 0, ([] : List (BitVec 128)), fun _ => default, (), 0, (), fun _ => (), 0, 0, ⟨0, show 0 < 2 ^ 32 by omega⟩⟩
  have ne : (⟨0, empty, [0], 0⟩ : Stm (Fin 1024 → Block) In Bytes Block) ≠ ⟨0, empty, [], 0⟩ := nofun
  exact ⟨a, b, c, Quantum.Lifting.tabled_random .., liars _ ![.one 0#256, .chi 0#256] _ (_, π) nofun ne, u,
    liars _ ![⟨.inner (.inl 0), ⟨0, Nat.one_pos⟩⟩, ⟨.grind 0#256 ⟨0, show 0 < 2 ^ 32 by omega⟩, ⟨0, Nat.one_pos⟩⟩] _ (_, π, 0) nofun ne,
    liars _ ![.inr (.inl (0#128, true, 0#128)), .inr (.inr (0#256, false, 0#128))] _ (_, π, 0) nofun ne⟩

/-- Owners in parts 1 and 2: one query over two points, of the proof system's oracles and of the outer hash, or of the public
oracles, and one claim. The last one sends a message before its claim. -/
def Owners {W : Ideal.World} {K X M V : Type} [Fintype K] [Nonempty K] {S : Scheme W K X M V} (L : S.Listed) (Y : Type) : Prop :=
  ∃ (y y' : Fin 2 → (W.Z ⊕ S.Z) ⊕ X × V) (v : ∀ i, S.Hashes Y (y i)) (v' : ∀ i, S.Hashes Y (y' i)) (c : (L.vrf Y).Claim),
    onProof (y 0) ∧ (y 1).isRight ∧ y' 0 ≠ y' 1 ∧ (∀ i, onWorld all (y' i)) ∧ (L.sub c).isSome ∧
    (let A := probing y v (.ret [c]); Core.Short 1 (fun _ => A) ∧ Counted all onProof 1 1 1 0 A) ∧
    Counted all second 1 1 1 0 (probing y v (.ret c)) ∧
    (let A := probing y' v' (.ret [c]); Leaves (·.length ≤ 1) A ∧ ∀ o, Counted all (onWorld o) 1 1 1 0 A) ∧
    let A : L.QOwner Y Unit X := probing (.inl ∘ y) v (.ask (.inr (c.1, ())) fun x => .ret [(c.1, x, c.2.2)])
    Leaves (·.length ≤ 1) A ∧ Counted first (Sum.elim onProof fun _ => false) 1 1 1 0 A ∧ Counted first onLast 1 1 1 0 A
theorem owners {W : Ideal.World} {K X M V Y : Type} [Fintype K] [Nonempty K] [Nonempty Y] {S : Scheme W K X M V} (L : S.Listed)
    (z : S.Z) {w w' : W.Z} (h : w ≠ w') (l) (x : X) (m : M) (v : V) (π : S.Pf) (hl : (L.ring l).isSome) : Owners L Y := by
  obtain ⟨ω, -⟩ := W.μ.support_nonempty
  let g : (c : _) → S.Hashes Y c := fun | .inl (.inl w) => W.g ω w | .inl (.inr z) => (S.ν z).support_nonempty.some | .inr _ => Classical.arbitrary Y
  refine ⟨![.inl (.inr z), .inr (x, v)], ![.inl (.inl w), .inl (.inl w')], fun _ => g _, fun _ => g _, (l, x, m, some (v, π)), rfl, rfl,
    by simpa using h, by simp [Fin.forall_fin_two, onWorld], ?_, ⟨probing_leaves _ _ le_rfl, probing_counted _ _ (fun _ => rfl) trivial⟩,
    probing_counted _ _ (fun _ => rfl) trivial, ⟨probing_leaves _ _ le_rfl, fun _ => probing_counted _ _ (fun _ => rfl) trivial⟩,
    probing_leaves _ _ fun _ => le_rfl, probing_counted _ _ (fun _ => rfl) ⟨le_rfl, fun _ => trivial⟩,
    probing_counted _ _ (fun _ => rfl) ⟨le_rfl, fun _ => trivial⟩⟩
  obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 hl
  simp [Listed.sub, e]

theorem scheme_read {S : Setup} {X M : Type} [Fintype X] {W₀} (L : (S.scheme X M W₀).Listed) (e : L.ring = (table _ Block S.N).spelled) :
    L.Read := Owned.table_read L e (fun _ _ p _ o => List.mem_ofFn.2 ⟨p, o⟩) fun _ _ _ u => u
/-- **Parts 1 and 2** at the code's parameters in the model's hashes, for 2^10 keys, inputs of 128 bits and outputs of 256. -/
theorem anyKey_met (W₀ : Ideal.World) :
    (let S := setup.scheme (BitVec 128) Bytes W₀; let v := setup.nv (BitVec 128) Bytes
      ∃ (L : S.Listed) (read plain tabled : _), let T : AnyKey .. := ⟨S, L, .random Pt.law, read, plain, tabled⟩
        L.ring = (table _ Block 1024).spelled ∧ Nonempty (T.S.St × T.S.Pf) ∧ T.S.QSound T.E₀ (wiredErr v) ∧
        (∀ s π, Law.Calls all (T.S.Γ.verify s π) v) ∧ (∀ l, ∀ g ∈ L.ring l, (T.S.T.keys g).length ≤ 1024) ∧
        Liars T.S ∧ Owners T.L (BitVec 256)) ∧
    Core.Spread ((unif (BitVec 128)).map id) (1 / 2 ^ 128) := by
  refine ⟨?_, fun a => ?_⟩
  · intro S v
    obtain ⟨⟨L₀, e, -⟩, -⟩ := coded_listed (BitVec 128) Bytes W₀ setup lanes
    let L : S.Listed := ⟨L₀.ring, L₀.keys, L₀.path, L₀.finds⟩
    have law := (asconHides setup (BitVec 128) Bytes small).1
    let π : Proof (setup.whole (BitVec 128) Bytes).ops :=
      ⟨0#128, 0, 0, ([] : List (BitVec 128)), fun _ => default, (), 0, (), fun _ => (), 0, 0, ⟨0, by decide⟩⟩
    exact ⟨L, scheme_read L e,
      ⟨fun _ _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, law.plain⟩, Quantum.Lifting.tabled_random .., e,
      ⟨⟨fun _ => 0, 0, [], 0⟩, π⟩, Top.modelSound setup _ _ W₀
        ⟨small.exact, small.basis, small.field, small.work, small.seed, small.salt, small.digest, small.com, small.groups, rfl⟩,
      law.verify, fun _ g _ => table_len (W := hashed W₀ (Option (BitVec 128)) Block) (N := setup.N) g,
      liars S ![.one 0#256, .chi 0#256] ⟨fun _ => 0, 0, [0], 0⟩ (⟨fun _ => 0, 0, [], 0⟩, π) nofun nofun,
      owners L (.one 0#256) (w := .inl none) (w' := .inl (some 0)) nofun (.replicate 1024 0) 0 [] 0 π
        (by show (L₀.ring _).isSome = true; rw [e]; exact spelled_some List.length_replicate)⟩
  · rw [PMF.map_id, PMF.uniformOfFintype_apply, show card (BitVec 128) = 2 ^ 128 by convert Code.card_bits 128]; norm_num
end Vrf.Ring.Witness
