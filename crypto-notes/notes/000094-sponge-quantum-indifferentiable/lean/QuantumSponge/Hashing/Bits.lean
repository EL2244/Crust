import QuantumSponge.Hashing.Scheme

/-! # Which bit of which state is which bit of a hash -/

noncomputable section
namespace QuantumSponge.Scheme
variable {Φ Z M Ω G Msg : Type} {b : ℕ} (C : Scheme Φ Z M Ω G Msg b)

/-- The hash function that is read from the states `f`. -/
def hashOf (f : List M → Word b) : Hash Msg := fun x => (f (C.path x.1 (x.2 / C.rate x.1))).bit (x.2 % C.rate x.1)

variable {C} {m : Msg} {i n L : ℕ}

theorem mod_lt_rate (h : i < C.length m) : i % C.rate m < C.rate m := Nat.mod_lt _ (C.rate_pos m h.pos)

/-- Each bit of a hash is read from only one place, ... -/
theorem hashOf_of_hashBit {p : List M} {i : Fin b} {x : Msg × ℕ} (h : C.hashBit p i = some x) (f : List M → Word b) :
    C.hashOf f x = f p i := by
  obtain ⟨⟨m, j⟩, owner, read⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨-, rfl⟩ := C.owner_eq_some.1 owner
  dsimp only at read
  split_ifs at read with inside
  cases read
  have div : (j * C.rate m + i) / C.rate m = j := Nat.div_eq_of_lt_le le_self_add (by linarith [inside.1])
  simp only [hashOf, div, Nat.mul_add_mod_of_lt inside.1]
  exact dite_eq_left i.2

/-- ... and from some place. -/
theorem hashOf_of_value (h : i < C.length m) {H : Hash Msg} {f : List M → Word b} {y : Word b}
    (value : f (C.path m (i / C.rate m)) = C.value H (C.path m (i / C.rate m)) y) : C.hashOf f (m, i) = H (m, i) := by
  have owner : C.owner (C.path m (i / C.rate m)) = some (m, i / C.rate m) :=
    C.owner_eq_some.2 ⟨lt_of_le_of_lt (Nat.cast_le.2 (Nat.div_mul_le_self _ _)) h, rfl⟩
  refine (dite_eq_left ((mod_lt_rate h).trans_le (C.rate_le m))).trans ?_
  simp only [value, Scheme.value, hashBit, owner, Option.bind_some, Nat.div_add_mod', mod_lt_rate h, h, and_self, ite_true, Option.elim]

theorem path_prefix_of_lt (h : i < n) : C.path m (i / C.rate m) <+: C.path m ((n - 1) / C.rate m) :=
  C.path_prefix m (Nat.div_le_div_right (by omega))

variable [Finite M]

theorem path_mem {j : ℕ} (short : (C.path m j).length ≤ L) : C.path m j ∈ C.pathsUpTo L :=
  C.mem_pathsUpTo.2 ⟨short, C.path_ne_nil m j, fun _ _ => C.not_terminal⟩

/-- A request for `n` bits is a construction query of the same cost. -/
theorem readsPath {ℓ w : ℕ} (cost : C.mode.evaluations (m, n) ≤ ℓ) (le : ℓ ≤ L) :
    (C.upTo L).ReadsPath ℓ fun f (i : Fin w) => if i.val < n ∧ i.val < C.length m then C.hashOf f (m, i) else 0 := by
  refine ⟨_, cost, .inr (path_mem (cost.trans le)), fun f f' same => funext fun i => ?_⟩
  dsimp only
  split_ifs with wanted
  · have inside := (mod_lt_rate wanted.2).trans_le (C.rate_le m)
    have := congrFun (congrFun (same _ (path_prefix_of_lt wanted.1)) (C.inner C.iv)) ⟨_, inside⟩
    simp only [Iteration.stateAt, ite_eq_right (C.path_ne_nil _ _)] at this
    simp only [hashOf, Word.bit, dite_eq_left inside]
    split_ifs at this with terminal
    exacts [this, by rwa [C.outer terminal (mod_lt_rate wanted.2), C.outer terminal (mod_lt_rate wanted.2)] at this]
  · rfl

end QuantumSponge.Scheme
