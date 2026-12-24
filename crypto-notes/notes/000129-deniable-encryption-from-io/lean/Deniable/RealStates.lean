import Deniable.Chain

/-!
# A real state looks simulated (Section 8.1)

The layers are programmed one at a time, from the front. This works because Alice is never dealt the master key behind any of
her function keys.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter

section
variable {α : Type} {n i : ℕ} {f g : Fin n → α}

theorem take_ofFn_congr (h : ∀ j : Fin n, j.val < i → f j = g j) : (List.ofFn f).take i = (List.ofFn g).take i :=
  List.ext_getElem (by simp) fun j lt _ => by simpa using h _ (by simp at lt; exact lt.1)

theorem take_ofFn_succ (f : Fin n → α) (i : Fin n) : (List.ofFn f).take (i + 1) = (List.ofFn f).take i ++ [f i] := by
  rw [List.take_succ_eq_append_getElem (by simp), List.getElem_ofFn]

end

namespace Chain
variable {W R : ℕ → Type} [∀ n, Coded (W n)] [∀ n, Coded (R n)] (S : Chain W R)

/-- **One layer.** An honest layer whose function key opens `w` looks like one that is programmed with the link's output on `w`.
Its other ciphertext looks random, unless the layer has the spare that opens it. -/
theorem layer_alike (b : ℕ → F2) (w w' : ∀ n, W n) {A : ∀ n, S.State n} (short : Short A) :
    (fun n => do
      let other ← S.E.gen n
      let c' ← S.E.encrypt (other.1, w' n)
      let (pk, msk) ← S.E.gen n
      let c ← S.E.encrypt (pk, w n)
      let K ← S.F.keyGen (msk, firstKeys (A n))
      pure (layer (b n) pk K other :: A n, (.inl (arrange (b n) c c') : S.Wire n))) ≋
    (fun n => do
      let C ← S.link (firstKeys (A n)) (w n)
      S.simulateLayer (b n, w' n) (A n, C)) := by
  have := S.nodes
  let programmed (n other c') : Law (S.State n × S.Wire n) := do
    let (pk, msk) ← S.E.gen n
    let c ← unif (Str (S.E.ciphertext n))
    let C ← S.link (firstKeys (A n)) (w n)
    let K ← S.F.program (msk, firstKeys (A n), c, C)
    pure (layer (b n) pk K other :: A n, .inl (arrange (b n) c c'))
  let halfway (n) := do let other ← S.E.gen n; let c' ← S.E.encrypt (other.1, w' n); programmed n other c'
  calc _
    _ ≋ halfway := .fix fun other _ => .fix fun c' _ => (S.F.simulation (fun n => firstKeys (A n)) w).reduce
      (fun n (pk, c, K) => pure (layer (b n) pk K (other n) :: A n, .inl (arrange (b n) c (c' n)))) (by advice [b, other, c', short])
    _ ≋ _ := by
      refine (S.F.pseudorandomness (fun _ => none) w' fun _ => .inl 0).reduce
        (fun n (pk, c', _) => if b n = 0 then halfway n else programmed n (pk, 0) c')
        (by advice [b, w, w', short]) (fun n => ?_) fun n => ?_
      all_goals by_cases h : b n = 0
      · reorder [ite_eq_left h]
      · reorder [halfway, programmed, layer, ite_eq_right h]
      · reorder [halfway, programmed, simulateLayer, ite_eq_left h]
      · reorder [programmed, simulateLayer, layer, ite_eq_right h]

/-- The first layer of a real state is simulated. Whichever its digit is, it leads down by a uniform block `x`. -/
theorem honest_cons (b : ℕ → F2) (V : ∀ n, W n) {rest : ℕ → List F2} (short : Short rest) :
    (fun n => S.honest (b n :: rest n) (V n)) ≋
    (fun n => do
      let x ← unif (Str n)
      S.honest (rest n) (S.extend (V n, x)) >>= S.simulateLayer (b n, S.extend (V n, addOne x))) := by
  let nodes (n) (t : Str n) := arrange (b n) (S.extend (V n, t)) (S.extend (V n, addOne t))
  calc _
    _ ≋ (fun n => do
        let t ← unif (Str n)
        let A ← S.deal n (rest n)
        let other ← S.E.gen n
        let c' ← S.E.encrypt (other.1, (nodes n t).2)
        let (pk, msk) ← S.E.gen n
        let c ← S.E.encrypt (pk, (nodes n t).1)
        let K ← S.F.keyGen (msk, firstKeys A)
        pure (layer (b n) pk K other :: A, (.inl (arrange (b n) c c') : S.Wire n))) := .of_eq fun n => by
      by_cases h : b n = 0 <;>
        reorder [honest, deal, dealLayer, Links.link, firstKeys_cons, Option.elim, layer, nodes, arrange, h, ite_true, ite_false]
    _ ≋ (fun n => do
        let t ← unif (Str n)
        let A ← S.deal n (rest n)
        let C ← S.link (firstKeys A) (nodes n t).1
        S.simulateLayer (b n, (nodes n t).2) (A, C)) :=
      .fix fun t _ => .fix fun A mem => S.layer_alike b _ _ (short_of_mem_support mem (by advice [short]))
    _ ≋ _ := .of_eq fun n => by
      by_cases h : b n = 0
      · reorder [honest, nodes, arrange, ite_eq_left h]
      · conv_rhs => rw [← unif_bind_addOne]
        reorder [honest, nodes, arrange, simulateLayer, ite_eq_right h]

variable {n : ℕ}

/-- The node that is reached from `V` by the first `i` blocks of `x`. -/
def descend (V : W n) (x : Fin n → Str n) (i : ℕ) : W n := ((List.ofFn x).take i).foldl (fun V t => S.extend (V, t)) V

@[ptime] theorem descend_time {α : Type} {e : α → Tree} {n i : α → ℕ} {V : ∀ a, W (n a)} {x : ∀ a, Fin (n a) → Str (n a)}
    (hn : PTime e n) (hV : PTime e V) (hx : PTime e x) (hi : PTime e i) : PTime e fun a => S.descend (V a) (x a) (i a) := by
  have := S.nodes.pull n hn
  polytime

/-- The node that a spare in layer `i` opens, when the chain leads to `x`. -/
def neighbour (V : W n) (x : Fin n → Str n) (i : Fin n) : W n := S.extend (S.descend V x i, addOne (x i))

/-- The first `i` layers are simulated, and the others are real. -/
def hybrid (b : Str n) (V : W n) (i : ℕ) : Law (S.State n × S.Wire n) := do
  let x ← unif (Fin n → Str n)
  let rest ← S.honest ((List.ofFn b).drop i) (S.descend V x i)
  S.simulateLayers rest ((List.ofFn fun j => (b j, S.neighbour V x j)).take i)

/-- The block `i` is not used by the first `i` layers, so it may be drawn separately. -/
theorem hybrid_succ (b : Str n) (V : W n) (i : Fin n) : S.hybrid b V (i + 1) = (do
    let x ← unif (Fin n → Str n)
    let t ← unif (Str n)
    let rest ← S.honest ((List.ofFn b).drop (i + 1)) (S.extend (S.descend V x i, t))
    let rest ← S.simulateLayer (b i, S.extend (S.descend V x i, addOne t)) rest
    S.simulateLayers rest ((List.ofFn fun j => (b j, S.neighbour V x j)).take i)) := by
  refine (unif_bind_update (K := fun _ => Str n) i _).trans (Law.bind_congr _ fun x => Law.bind_congr _ fun t => ?_)
  have before {j : ℕ} (le : j ≤ i) : S.descend V (Function.update x i t) j = S.descend V x j :=
    congrArg (List.foldl _ V) (take_ofFn_congr fun k lt => Function.update_of_ne (Fin.ne_of_val_ne (lt.trans_le le).ne) ..)
  have next : S.descend V (Function.update x i t) (i + 1) = S.extend (S.descend V x i, t) := by
    rw [← before le_rfl, descend, take_ofFn_succ, List.foldl_append, Function.update_self]
    rfl
  rw [next, take_ofFn_succ, take_ofFn_congr (g := fun j => (b j, S.neighbour V x j)) fun j lt => by
    simp only [neighbour, before lt.le, Function.update_of_ne (Fin.ne_of_val_ne lt.ne)]]
  simp only [simulateLayers_append, neighbour, before le_rfl, Function.update_self]
  rfl

/-- **Lemma 8.1.** A real state and its input look like a simulated one with the same counter, which leads to a uniform position. -/
theorem honest_alike_simulate (b : ∀ n, Str n) (V : ∀ n, W n) :
    (fun n => S.honest (List.ofFn (b n)) (V n)) ≋
    (fun n => do
      let x ← unif (Fin n → Str n)
      S.simulate (b n) (S.neighbour (V n) x) (S.finish (S.descend (V n) x n))) := by
  have := S.nodes
  calc _
    _ ≋ fun n => S.hybrid (b n) (V n) 0 := .of_eq fun n => (Law.bind_const _ _).symm
    _ ≋ fun n => S.hybrid (b n) (V n) n := .hybrid ⟨fun n => n, .self⟩ (fun n => S.hybrid (b n) (V n)) fun i lt => ?_
    _ ≋ _ := .of_eq fun n => by
      simp only [hybrid, List.drop_of_length_le List.length_ofFn.le, List.take_of_length_le List.length_ofFn.le]
      rfl
  let digit (n) := (List.ofFn (b n)).getD (i n) 0
  let front (n x rest) := S.simulateLayers rest ((List.ofFn fun j => (b n j, S.neighbour (V n) x j)).take (i n))
  calc _
    _ ≋ (fun n => do
        let x ← unif (Fin n → Str n)
        S.honest (digit n :: (List.ofFn (b n)).drop (i n + 1)) (S.descend (V n) x (i n)) >>= front n x) :=
      .of_eventuallyEq <| (eventually_gt_atTop 0).mono fun n pos => by
        rw [hybrid, List.drop_eq_getElem_cons (by simpa using lt n pos), List.getElem_eq_getD 0]
    _ ≋ (fun n => do
        let x ← unif (Fin n → Str n)
        (do let t ← unif (Str n)
            S.honest ((List.ofFn (b n)).drop (i n + 1)) (S.extend (S.descend (V n) x (i n), t)) >>=
              S.simulateLayer (digit n, S.extend (S.descend (V n) x (i n), addOne t))) >>= front n x) :=
      .fix fun x _ => (S.honest_cons digit _ (by advice [b, i])).replace (by advice [b, V, x, i])
    _ ≋ _ := .of_eventuallyEq <| (eventually_gt_atTop 0).mono fun n pos => by
      rw [S.hybrid_succ (b n) (V n) ⟨i n, lt n pos⟩, show digit n = b n ⟨i n, lt n pos⟩ by simp [digit, lt n pos]]
      rfl

end Chain
end Deniable
