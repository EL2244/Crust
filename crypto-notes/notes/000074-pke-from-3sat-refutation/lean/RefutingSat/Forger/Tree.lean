import RefutingSat.Forger.Imitation
import RefutingSat.Translation.Formulas

/-!
# A tree of stretches (Lemma 8.6)

Take a cipher whose messages hold two keys and one more bit. Each node of a binary tree has a ciphertext, and its key
opens the keys of the two children and one bit of output. The nodes are numbered level by level, so output number `j`
needs only about `log j` decryptions. This replaces the paper's two subtrees of different depths.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography

/-- There is a **structured-seed generator** (Definition 8.5) with keys of `lam` bits and `N` outputs, at the level `L`.
The key and the public string have any joint distribution. Each level of the tree costs a factor `2 ^ w` in the size of
a formula, and `4 ^ w` gates in a circuit. -/
def HasGenerator (lam N w L : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (G : ℕ → Str lam × (ι → F2) → F2),
    (∀ h, ∀ j < 2 ^ h, HasFormula (G j) (2 ^ ((h + 1) * w)) ((h + 1) * w) ∧ HasCirc (G j) ((h + 1) * 4 ^ w)) ∧
    ∀ n ≤ N, ∃ seed : Law (Str lam × (ι → F2)),
      (seed.map fun x => (x.2, fun j : Fin n => G j x)) ≈[2 ^ L, 1 / 2 ^ L] unif _

variable {X Text K : Type} [Bits X] [Bits Text] [Fintype K] {w : ℕ}

theorem HasFormula.exists_hasCirc {f : X → F2} {s d : ℕ} (h : HasFormula f s d) : ∃ c < s, HasCirc f c := by
  induction h with
  | input mem => exact ⟨0, one_pos, IsProj.hasCirc fun _ => mem⟩
  | add _ _ first second =>
    obtain ⟨⟨a, _, ha⟩, b, _, hb⟩ := And.intro first second
    exact ⟨a + b + 1, by omega, ha.op (· + ·) hb⟩
  | mul _ _ first second =>
    obtain ⟨⟨a, _, ha⟩, b, _, hb⟩ := And.intro first second
    exact ⟨a + b + 1, by omega, ha.mul hb⟩
  | mono _ larger _ ih => exact ih.imp fun _ hc => ⟨hc.1.trans_le larger, hc.2⟩

/-- The key of node `j`. The children of this node are `2j + 1` and `2j + 2`. -/
def nodeKey (dec : Text → (K → F2) → Option (Fin 2 × K) → F2) (root : K → F2) (text : ℕ → Text) : ℕ → K → F2
  | 0 => root
  | j + 1 => fun a => dec (text (j / 2)) (nodeKey dec root text (j / 2)) (some (⟨j % 2, Nat.mod_lt _ two_pos⟩, a))
decreasing_by omega

variable {dec : Text → (K → F2) → Option (Fin 2 × K) → F2}

/-- Encrypt from the last node back to the root. The keys `rest` of the nodes from `N` on have been chosen already. -/
theorem encrypt_tree {ideal : Law Text} {S : ℕ} {ε : ℝ}
    (cipher : ∀ message, Imitates (fun text => ∃ key, dec text key = message) ideal S ε) (out : ℕ → F2) (N : ℕ)
    (rest : ℕ → K → F2) :
    Imitates (fun text : Fin N → Text => ∃ key : ℕ → K → F2, (∀ j, N ≤ j → key j = rest j) ∧
      ∀ j : Fin N, dec (text j) (key j) = fun o => o.elim (out j) fun c => key (2 * j + 1 + c.1) c.2)
      (ideal.iid (Fin N)) S (N * ε) := by
  induction N generalizing rest with
  | zero => exact (Imitates.of_forall fun _ => ⟨rest, fun _ _ => rfl, fun j => j.elim0⟩).mono le_rfl (by simp)
  | succ N ih =>
    refine (cipher fun o => o.elim (out N) fun c => rest (2 * N + 1 + c.1) c.2).snoc fun last ⟨k, opens⟩ =>
      (ih (Function.update rest N k)).imp fun text ⟨key, same, earlier⟩ => ?_
    have later (j) (h : N + 1 ≤ j) : key j = rest j := by rw [same j (by omega), Function.update_of_ne (by omega)]
    refine ⟨key, later, Fin.lastCases ?_ fun j => by simpa using earlier j⟩
    rw [Fin.snoc_last, Fin.val_last, same N le_rfl, Function.update_self, opens]
    simp only [later (2 * N + 1 + _) (Nat.le_add_right_of_le (by omega))]

/-- A node of depth `h` is opened by `h + 1` decryptions. -/
theorem node_is_simple (formula : ∀ o, HasFormula (fun p : Text × (K → F2) => dec p.1 p.2 o) (2 ^ w) w)
    (short : Fintype.card K ≤ 2 ^ w) {root : X → K → F2} {text : X → ℕ → Text} (root_proj : IsProj root)
    (text_proj : ∀ j, IsProj (text · j)) (h j : ℕ) (shallow : j < 2 ^ h) (o : Option (Fin 2 × K)) :
    HasFormula (fun x => dec (text x j) (nodeKey dec (root x) (text x) j) o) (2 ^ ((h + 1) * w)) ((h + 1) * w) ∧
      HasCirc (fun x => dec (text x j) (nodeKey dec (root x) (text x) j) o) ((h + 1) * 4 ^ w) := by
  have circ (o) : HasCirc (fun p : Text × (K → F2) => dec p.1 p.2 o) (2 ^ w) :=
    (formula o).exists_hasCirc.elim fun _ hc => hc.2.mono hc.1.le
  have deeper {key : X → K → F2} {h : ℕ} (hk : ∀ a, HasFormula (key · a) (2 ^ (h * w)) (h * w)) (j o) :
      HasFormula (fun x => dec (text x j) (key x) o) (2 ^ ((h + 1) * w)) ((h + 1) * w) := by
    refine ((formula o).comp (f := fun x => (text x j, key x)) (e := h * w) (Nat.two_pow_pos (h * w)) ?_).mono
      (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by linarith)) (by linarith)
    rintro (i | ⟨a, _⟩)
    · exact (HasFormula.proj ((text_proj j).bit i)).mono (Nat.two_pow_pos _) le_rfl
    · exact hk a
  have keys : (∀ a, HasFormula (fun x => nodeKey dec (root x) (text x) j a) (2 ^ (h * w)) (h * w)) ∧
      HasCirc (fun x => nodeKey dec (root x) (text x) j) (h * 4 ^ w) := by
    induction j using Nat.strong_induction_on generalizing h with | _ j ih => ?_
    rcases j with _ | j
    · simp only [nodeKey]
      exact ⟨fun a => (HasFormula.proj ((IsProj.apply a).comp root_proj)).mono (Nat.two_pow_pos _) le_rfl,
        root_proj.hasCirc⟩
    · obtain _ | h := h
      · omega
      obtain ⟨parent_formula, parent_circ⟩ := ih (j / 2) (by omega) h (by omega)
      simp only [nodeKey]
      refine ⟨fun a => deeper parent_formula _ _, ((HasCirc.pi_const fun a => circ (some (_, a))).comp
        (((text_proj (j / 2)).hasCirc (s := 0)).prodMk parent_circ)).mono ?_⟩
      have : 4 ^ w = 2 ^ w * 2 ^ w := Nat.mul_pow 2 2 w
      nlinarith [Nat.mul_le_mul_right (2 ^ w) short]
  refine ⟨deeper keys.1 j o, ((circ o).comp (((text_proj j).hasCirc (s := 0)).prodMk keys.2)).mono ?_⟩
  linarith [Nat.pow_le_pow_left (show 2 ≤ 4 by omega) w]

/-- **Lemma 8.6.** A cipher that doubles its key, and whose ciphertexts look like uniform strings, gives a generator. -/
theorem hasGenerator_of_cipher [Finite Text] [Nonempty Text] [Nonempty (Idx Text)] {lam N L : ℕ} {ε : ℝ}
    (strings : Function.Bijective (bits : Text → _))
    (formula : ∀ o, HasFormula (fun p : Text × (K → F2) => dec p.1 p.2 o) (2 ^ w) w)
    (cipher : ∀ message, Imitates (fun text => ∃ key, dec text key = message) (unif Text) (2 ^ L) ε)
    (short : Fintype.card K ≤ 2 ^ w) (long : 2 ^ w ≤ lam) (pos : 0 < N) (advantage : N * ε ≤ 1 / 2 ^ L) :
    HasGenerator lam N w L := by
  classical
  obtain ⟨place⟩ : Nonempty (K ↪ Fin lam) := Function.Embedding.nonempty_of_card_le (by simpa using short.trans long)
  let code := Equiv.ofBijective _ strings
  let write (text : Fin N → Text) (i : Fin N × Idx Text) : F2 := code (text i.1) i.2
  let read (χ : Fin N × Idx Text → F2) (j : ℕ) : Text := code.symm fun i => χ (⟨j % N, Nat.mod_lt _ pos⟩, i)
  have read_write (text) (j : Fin N) : read (write text) j = text j := by
    simp only [read, write, Nat.mod_eq_of_lt j.2]
    exact code.symm_apply_apply _
  have read_proj (j) : IsProj (read · j) := fun i => by
    have bit_symm (y) : bit i (code.symm y) = y i := congrFun (code.apply_symm_apply y) i
    simp only [read, bit_symm]
    exact IsProj.apply (δ := fun _ => F2) _ ()
  have write_unif : ((unif Text).iid (Fin N)).map write = unif _ := by
    rw [← unif_fun]
    refine law_bijective ⟨fun t t' e => funext fun j => by rw [← read_write t, e, read_write],
      fun χ => ⟨fun j => code.symm fun i => χ (j, i), funext fun i => by simp [write]⟩⟩
  refine ⟨Fin N × Idx Text, inferInstance, ⟨⟨0, pos⟩, Classical.arbitrary _⟩,
    fun j x => dec (read x.2 j) (nodeKey dec (fun a => x.1 (place a)) (read x.2) j) none,
    fun h j shallow => node_is_simple formula short (.pi fun a => (IsProj.apply _).comp IsProj.id.fst)
      (fun j => (read_proj j).comp IsProj.id.snd) h j shallow none, fun n few => ?_⟩
  have every (y : Str n) : Imitates
      (fun χ => ∃ root, ∀ j : Fin n, dec (read χ j) (nodeKey dec root (read χ) j) none = y j)
      (unif _) (2 ^ L) (1 / 2 ^ L) := by
    rw [← write_unif]
    refine ((encrypt_tree cipher (fun j => if h : j < n then y ⟨j, h⟩ else 0) N 0).mono le_rfl advantage).map
      (.pi fun i => (IsProj.apply i.1).bit i.2) fun text ⟨key, _, opens⟩ => ⟨key 0, fun j => ?_⟩
    have found (j : ℕ) (lt : j < N) : nodeKey dec (key 0) (read (write text)) j = key j := by
      induction j using Nat.strong_induction_on with | _ j ih => ?_
      rcases j with _ | j
      · rw [nodeKey]
      · rw [nodeKey, ih _ (by omega) (by omega), read_write text ⟨j / 2, by omega⟩, opens ⟨j / 2, by omega⟩]
        exact congrArg key (show 2 * (j / 2) + 1 + j % 2 = j + 1 by omega)
    rw [found j (by omega), read_write text ⟨j, by omega⟩, opens ⟨j, by omega⟩]
    exact dite_eq_left j.2
  rw [← unif_prod_unif]
  refine ((Imitates.uniform_message every).exists_law _ (fun _ => True) fun p ⟨root, outputs⟩ =>
    ⟨(Function.extend place root 0, p.1), trivial, ?_⟩).imp fun _ h => h.2
  simp only [place.injective.extend_apply, outputs]

end RefutingSat
