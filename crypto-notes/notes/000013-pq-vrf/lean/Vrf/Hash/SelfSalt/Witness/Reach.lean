import Vrf.Hash.SelfSalt.Main
/-! # Any number of runs, owners who act on the beacon, and the claims at the byte map -/
noncomputable section
namespace Vrf.Hash.SelfSalt.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core Vrf.Hash.Bias
variable {X Msg D : Type} {w m N : ℕ} [Fact (w ≤ 32)] (e : Point w Msg ↪ X)

/-- The game on any key judges all runs, however many. So 32 last values win it. -/
def AnyRuns : Prop := (∀ (X K V : Type) (k : K) (l : List (List V)) fits bad,
    presents (X := X) (fun _ h => pure (some h)) fits bad (pure (k, l)) = if fits l ∧ bad {h | h ∈ l} then 1 else 0) ∧
  ∀ X, presents (X := X) (fun (_ : Unit) h => pure (some h)) (fun _ => True) (¬ Sound ·)
    (pure ((), (List.range 32).map ([0, ·]))) = 1
/-- Honest keys, and the outputs that `claims` picks from the beacon. -/
def honest (claims : Node → List (Fin m × Fin N × D)) : Owner X w m D where
  σ := Fin m → List (Str w)
  first := (fun k => (fun i => (k i).1, fun i => (k i).2)) <$> each m fun _ => keygen e N
  rest c β := pure ((claims β).map fun x => (x.1, (((c x.1).drop 2).take (x.2.1 + 1)).map .next, x.2.2))
/-- Hashes its output after the beacon, and names it as the datum of a second output. -/
def echo (inp : Fin 1 → Node → Node → Msg) : Owner X w 1 Node where
  σ := Key w
  first := do let u ← step (oracle e) 0 1 0 0; pure (fun _ => ⟨0, u, 0⟩, ⟨0, u, 0⟩)
  rest k β := do let y ← output (oracle e) k 1 0 (inp 0 β 0); pure [(0, [.next 0], 0), (0, [.next 0], y)]
/-- In the game on bias an owner shows any list of keys, slots and data. The owner, the wanted lists and the messages read
one beacon. -/
def Serves : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X),
  (∀ (D : Type) m N inp (claims : Node → List (Fin m × Fin N × D)),
    steers e N inp (fun _ β l => l.map (fun y => (y.1, y.2.1, y.2.2.1)) = claims β) 0 (honest e claims) = 1) ∧
  ∀ inp, steers e 1 inp (fun _ _ l => ∃ y y', l = [(0, 0, 0, y), (0, 0, y, y')]) 0 (echo e inp) = 1
/-- The claims at 136 bits and the byte map, for n keys of up to 2^31 slots, with each count written out. -/
def Levels : Prop := ∃ e : Point 17 Bytes ↪ Bytes, (∀ p, e p = p.bytes) ∧ ∀ (q s n N : ℕ), N ≤ 2 ^ 31 →
  let salts : ℝ := n * (n - 1) / 2 ^ 129; let keys : ℝ := n * (N + 1)
  (∀ A, Calls A q → forks e s A ≤ (q + s + 2) / 2 ^ 128) ∧
  (∀ A, Calls A q → q + 2 ≤ 2 ^ 128 → both e A ≤ 249 * (q + 2) / 2 ^ 136) ∧
  (∀ A, (∀ k, Calls (A k) q) →
    outsider e n N s A ≤ (q + s + 1) / 2 ^ 136 + salts ∧ outsider e n N s A ≤ (q + s + keys + 2) / 2 ^ 128) ∧
  (∀ d h : ℕ, (∀ A : Alg .., Queries A q d h → forks e s (A.shadow ()) ≤ 10 * (q + h + s + 2) ^ 2 / 2 ^ 128) ∧
    (∀ A : Alg .., Queries A q d h → q + h + 32 ≤ 2 ^ 63 → both e (A.shadow ()) ≤ 10 * (q + h + 2) ^ 2 / 2 ^ 128) ∧
    ∀ A : Alg .., Queries A q d h → outsider e n N s A.shadow ≤ 10 * (q + h + s + 1) ^ 2 / 2 ^ 136 + salts ∧
      outsider e n N s A.shadow ≤ 10 * (q + h + s + keys + 2) ^ 2 / 2 ^ 128) ∧
  Secrecy.Secret (layout e n N).sim (1 / 2 ^ 136) salts ∧
  ∀ (D : Type) [Fintype D] (inp : Fin n → Node → D → Bytes) want (ε : ℝ) (A : Owner Bytes 17 n D) (q' : ℕ),
    (Function.Injective fun c : Fin n × Node × D => inp c.1 c.2.1 c.2.2) → Allowed N want ε → Calls A.first q → q + 2 ≤ 2 ^ 128 →
    (∀ σ β, Calls (A.rest σ β) q') → steers e N inp want s A ≤ ε + (q + 2) / 2 ^ 128 + q / 2 ^ 256 + n * (q' + s + 1) / 2 ^ 136
/-- Strings can name account, beacon and datum. At 128 bits the self-salting chain withstands the 2^65 hashes that break the
plain chain. From 30 slots on the mean number of values is at most 2. Honest runs may mix both kinds of proof. -/
def Uses : Prop := (∃ inp : Fin (2 ^ 32) → Node → Node → Bytes, Function.Injective fun c : _ × _ × _ => inp c.1 c.2.1 c.2.2) ∧
  (∀ (X Msg : Type) (e : Point 16 Msg ↪ X) A, Calls A (2 ^ 65) → forks e 0 A ≤ 1 / 2 ^ 54) ∧
  (∀ (V : Type) (C : Set (List V)) (n : ℕ), Sound C → 30 ≤ n → ∑ t ∈ Finset.range n, (values C t).encard ≤ 2 * n) ∧
  ∀ (H : Point 17 Bytes → Node) N ρ y z (l : List ℕ), l.length + l.sum = N + 1 → let c : List (Str 17) := chain (M := Id) H N ρ y z
    check (M := Id) H ⟨ρ, c.getD 0 0, c.getD 1 0⟩ (proofs (c.getD · 0) 0 l) = some (c.drop 2)

theorem anyRuns : AnyRuns := by
  have a (X K V : Type) (k : K) (l : List (List V)) (fits bad) : presents (X := X) (fun _ h => pure (some h)) fits bad
      (pure (k, l)) = if fits l ∧ bad {h | h ∈ l} then 1 else 0 := by
    have : l.mapM (fun h => (pure (some h) : Code X _)) = pure (l.map some) := by induction l <;> simp [*]
    simp only [presents, pure_bind, this, pr_ret]
    simp
  refine ⟨a, fun X => (a ..).trans (if_pos ⟨trivial, ?_⟩)⟩
  convert Main.pins.2.2.2.2.1 using 2
  ext; simp [eq_comm]
theorem history_take {V : Type} {f : ℕ → V → V → V} {h : List V} : ∀ {i u v} (n : ℕ), History f i u v h → History f i u v (h.take n) := by
  induction h with
  | nil => simp
  | cons z l ih => rintro i u v (_ | n) a; exacts [trivial, ⟨a.1, ih n a.2⟩]
theorem serves : Serves := fun w _ X Msg e => by
  refine ⟨fun D m N inp claims => sure fun g a ha => ?_, fun inp => sure fun g a ha => ?_⟩
  · simp only [honest, fixed_seq, Bias.fixed_map, fixed_pure, fixed_sample, fixed_mapM (fixed_shown e N _ _ _ g), PMF.pure_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at ha
    obtain ⟨_, ⟨k, hk, rfl⟩, β, -, rfl⟩ := ha
    have one (x : Fin m × Fin N × D) : ∃ y, shownAt e N (fun i => (k i).1) inp β g
        (x.1, (((k x.1).2.drop 2).take (x.2.1 + 1)).map .next, x.2.2) = some (x.1, x.2.1, x.2.2, y) := by
      obtain ⟨h, l⟩ := mem_keygen e (mem_each hk x.1)
      have l' : (((k x.1).2.drop 2).take (x.2.1 + 1)).length = x.2.1 + 1 := by rw [List.length_take, l]; omega
      have c := ((Main.histories _ _ 0 _ _).1 _).trans (if_pos (history_take (x.2.1 + 1) h))
      exact ⟨_, (congrArg (Option.bind · _) c).trans ((dif_pos (by rw [l']; omega)).trans
        (congrArg some (Prod.ext rfl (Prod.ext (Fin.ext (by simp only [l']; omega)) rfl))))⟩
    choose y hy using one
    simp only [List.map_map, Function.comp_def, hy]
    refine ⟨?_, by simp, by simp [List.reduceOption, List.filterMap_map, Function.comp_def]⟩
    simp [skips, Move.skips, List.map_flatten, List.sum_flatten, Function.comp_def]
  · simp only [echo, output, oracle, fixed_seq, fixed_step, fixed_pure, fixed_sample, fixed_mapM (fixed_shown e 1 _ _ _ g),
      show ∀ x, fixed g (call x : Code X Node) = .pure (g x) from fun _ => rfl, PMF.pure_bind, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at ha
    obtain ⟨β, -, rfl⟩ := ha
    simp [shownAt, one_slot, skips, Move.skips, outOf, List.reduceOption]
theorem levels : Levels := by
  refine ⟨⟨_, Main.sizes.2.2.2 17⟩, fun _ => rfl, fun q s n N hN => ?_⟩
  generalize (⟨_, _⟩ : Point 17 Bytes ↪ Bytes) = e
  have l : N + 1 < 2 ^ 32 := by omega
  have M : (256 : ℝ) ^ 17 = 2 ^ 136 := by norm_num
  have u := Main.unique17 _ _ e s; have p := Main.noPair 17 _ _ e
  have o := Main.outsiders.2 _ _ e n N s; have o' := Main.outsidersAlone 17 _ _ e n N s l
  refine ⟨fun A a => (u.1 (fun _ => A) q fun _ => a).trans_eq (by push_cast; ring),
    fun A a b => (p.1 (fun _ => A) q fun _ => a).trans ((Main.figures q).1 b).1,
    fun A a => ⟨(o'.1 A q a).trans_eq (by rw [M]; push_cast; ring), (o.1 A q a).trans_eq (by push_cast; ring)⟩,
    fun d h => ⟨fun A a => (u.2 A q d h a).trans_eq (by push_cast; ring),
      fun A a b => (p.2 A q d h a).trans (((Main.figures (q + h)).2 b).1.trans_eq (by push_cast; ring)),
      fun A a => ⟨(o'.2 A q d h a).trans_eq (by rw [M]; push_cast; ring), (o.2 A q d h a).trans_eq (by push_cast; ring)⟩⟩,
    by rw [← M]; exact (Main.secret 17 _ _ e n N l).1, fun D _ inp want ε A q' j al a b c => ?_⟩
  have := Main.unbiased 17 _ _ D e n N s q q' inp want ε A (by omega)
    (fun i β d i' β' d' h => by simpa using j (a₁ := (i, β, d)) (a₂ := (i', β', d')) h) al a c
  have f := ((Main.figures q).1 b).2
  rw [M] at this; linarith
theorem uses : Uses := by
  refine ⟨⟨fun i β d => be 4 i ++ .ofFn β ++ .ofFn d, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => ?_⟩,
    fun X Msg e A a => ((Main.unique 16 _ _ e 0).1 (fun _ => A) _ fun _ => a).trans Main.plainBreaks.1,
    fun V C n s l => (Main.mean V C n s).trans (by exact_mod_cast (by omega : n + 30 ≤ 2 * n)), fun H N ρ y z l h => ?_⟩
  swap
  · obtain ⟨a, b⟩ := Main.correct 17 _ H N ρ y z l
    exact (b h.le).trans (congrArg some (List.take_of_length_le (by rw [List.length_drop, a]; omega)))
  obtain ⟨h, c⟩ := List.append_inj h (by simp only [List.length_append, be_length, List.length_ofFn])
  obtain ⟨a, b⟩ := List.append_inj h (by simp only [be_length])
  exact Prod.ext (be4_inj a) (Prod.ext (List.ofFn_inj.1 b) (List.ofFn_inj.1 c))
theorem reach : AnyRuns ∧ Serves := ⟨anyRuns, serves⟩
theorem atBytes : Levels ∧ Uses := ⟨levels, uses⟩
end Vrf.Hash.SelfSalt.Witness
